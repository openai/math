module
public import OAI.NumberTheory.BSD.C06.Marked.Camera
public import OAI.NumberTheory.BSD.C06.Marked.Light
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map
import OAI.NumberTheory.BSD.C04.Packet.Slice
import OAI.NumberTheory.BSD.C04.Packet.Pi
import OAI.NumberTheory.BSD.C04.Herm.SliceGood
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.Cat.Zero

/-!
# The model and packets for first transfer

Verify the initial model in `Camera`:

* `good` — rank consistency on adjoining an atom. For a pure tile,
the trailing width may vary, giving a morphism of wall systems.
Thus apply the comparison lemma for ranks (`Comparison`).
* `lighting` — at a diagonal spectator, assemble packets by slices
and sums. Projectors on a fixed trailing block extend to natural
endomorphisms as the spectator varies freely; across splits by
chart coherence.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked.Camera
open ShaFiniteness Stage Obj Transfer RankCircuits.EC OrderDual
open scoped ShaFiniteness.AddSeed

@[expose] public def Comparison (C : Stage) : Prop :=
  ∀ {ι : Type} [Finite ι] {r s} (U : WallSys ι ℚ C r) (V : WallSys ι ℚ C s)
    (f : ∀ A, U.obj A ⟶ₒ V.obj A),
    U.D.Intertwine V.D (GOp.lift f) →
    ∀ A, (f A).rk = (f 1).rk * algebraMap ℚ ℝ A.delta


variable {ι : Type} [Finite ι]

section
variable {C : Stage} {X Y : Herm ι ℚ → C.Obj}
    {D : WallAct WallPos.weight X} {D' : WallAct WallPos.weight Y}

def Traces (D : WallAct WallPos.weight X) (D' : WallAct WallPos.weight Y)
    (f : ∀ A, X A ⟶ₒ Y A) : Prop :=
  ∀ p A B, Sq (f A) (f B) ((D p).run A B) ((D' p).run A B)

omit [Finite ι] in
lemma traces {f : ∀ A, X A ⟶ₒ Y A}
    (h : ∀ p A B, A + WallPos.weight p = B →
      Sq (f A) (f B) ((D p).run A B) ((D' p).run A B)) : Traces D D' f := by
  intro p A B
  by_cases e : A + WallPos.weight p = B
  · exact h p A B e
  rw [GOp.off _ (by rwa [WallAct.deg]), GOp.off _ (by rwa [WallAct.deg])]
  constructor
  simp

omit [Finite ι] in
lemma traces_iso (f : ∀ A, X A ≅ₒ Y A) (h : Traces D D' (fun A => (f A).hom)) :
    (D.Cover → D'.Cover) ∧ (D.Triangle → D'.Triangle) := by
  let l : GradeLink (AddFun.id C) (AddFun.id C) X Y := ⟨fun A => ⟨f A⟩⟩
  have hf : l.Walls D D' := fun p A B => (AddFun.Link.relHom_iff_sq ..).mpr (h p A B)
  exact ⟨fun hd _ _ e A => hf.coverAt (hd e A), hf.triangle⟩
end

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ}
  {P : Shape S.A.N} {w : SymPacket S E K}
  (c : Camera P w) {d : P.S.Obj}

section Images
variable (w ι)

abbrev blown (X : S.A.N.Obj) : PacketSys S E ι :=
  (w.packet ι).amp X

abbrev plate (a : Tile ℚ) (X : S.A.N.Obj) : PacketSys S E ι :=
  (blown _ w X).slice (.blockInr a.A)

abbrev roll (s : P.Sheet d) : PacketSys S E ι :=
  PacketSys.pi (fun i => plate ι w (s.a i) (s.X i))

variable {ι}

lemma blown_wall (X : S.A.N.Obj) (p) {A B : Herm ι ℚ}
    (e : A + WallPos.weight p = B) :
    ((blown ι w X).D p).run A B = (scene w).map (Tile.wall p e) X.id := by
  change (rfTenRight _ X).map ((w.D p).run A B) = (w.map (Tile.wall p e)).rfTen X.id
  rw [rfTenRight_map, SymWall.map_wall]

lemma plate_wall (a : Tile ℚ) (X : S.A.N.Obj) (p) {A B : Herm ι ℚ}
    (e : A + WallPos.weight p = B) :
    ((plate ι w a X).D p).run A B = (scene w).map (a.id.block (Tile.wall p e)) X.id := by
  let r : Herm.Slice ι (a.ι ⊕ ι) ℚ := .blockInr a.A
  have h : r.w A + WallPos.weight (WallPos.pad r.e p) = r.w B := by
    rw [← r.add_weight, e]
  refine (WallAct.slice_run (blown _ w X).D r p A B).trans ?_
  rw [blown_wall w X _ h]
  refine congrArg (fun f => (scene w).map f X.id) (Tile.Edge.ext ?_ ?_)
  · apply Equiv.ext; rintro (_|_) <;> rfl
  · rw [Tile.wall_w, Tile.Edge.block_w, Tile.id_w, map_zero, zero_add]
    rfl

lemma plate_vol (a : Tile ℚ) (X : S.A.N.Obj) (A : Herm ι ℚ) :
    ((plate ι w a X).W A).vol = atomVol a X * algebraMap ℚ ℝ A.delta := by
  change ((w.obj (a.A.block A)).rfTen X).vol = _
  rw [vol_rfTen, (w.sys _).vol, Herm.delta_block, map_mul, one_mul, mul_right_comm]
  rfl

variable (ι) [SlotAPI]

lemma blown_valid (X : S.A.N.Obj) :
    (blown ι w X).Valid .full X.vol K := by
  simpa only [mul_one] using (w.valid ι).amp X

lemma plate_cover (a : Tile ℚ) (X : S.A.N.Obj) :
    (plate ι w a X).D.Cover := by
  by_cases h : a.A.PD
  · exact (blown_valid _ w X).toBase.sys.cover.slice (Herm.Slice.ok_blockInr h)
  · intro _ _ _ A _ _ _
    have : Subsingleton ((plate ι w a X).W A) := by
      apply vol_eq_zero.mp
      rw [plate_vol, atomVol, Herm.delta_of_not h, map_zero, zero_mul, zero_mul]
    exact Subsingleton.elim ..

lemma plate_valid (a : Tile ℚ) (ha : a.A.PD) (hd : a.A.IsDiag) (X : S.A.N.Obj) :
    (plate ι w a X).Valid .full (atomVol a X) K := by
  rw [atomVol, ha.delta, mul_comm]
  exact (blown_valid _ w X).slice (Herm.Slice.good_blockInr ha hd)

end Images

lemma screen_motion (ι : Type) [Finite ι] (s : P.Sheet d) :
    Traces ((P.rep (front c.M d)).wall ι) (roll ι w s).D (fun A => (c.screen s A.tile).hom) := by
  refine traces fun p A B e => ?_
  rw [TileRep.wall_run _ _ e]
  have hw :
      ((roll ι w s).D p).run A B =
        Hom.piMap (fun i => (scene w).map ((s.a i).id.block (Tile.wall p e)) (s.X i).id) :=
    congrArg Hom.piMap (funext fun i => plate_wall w (s.a i) (s.X i) p e)
  rw [hw]
  exact c.screen_nat s _

lemma volume (s : P.Sheet d) :
    (c.M.obj d).vol = ∑ i, atomVol (s.a i) (s.X i) :=
  (s.bip.vol c.M).trans (Finset.sum_congr rfl (fun _ _ => c.vol_atom ..))

section Rank
variable [SlotAPI]

lemma front_valid (d : P.S.Obj) : (P.rep (front c.M d)).Valid (c.M.obj d).vol := by
  obtain ⟨s⟩ := c.free.sheet d
  constructor
  · intro a
    refine (c.screen s a).vol_eq.trans ((vol_pi _).trans ?_)
    rw [c.volume s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => plate_vol w (s.a i) (s.X i) a.A
  · intro ι _
    apply (traces_iso (D := (roll ι w s).D) (fun A => (c.screen s A.tile).symm)
      (fun p A B => (c.screen_motion ι s p A B).vinv)).1
    exact WallAct.Cover.pi (fun i => plate_cover ι w (s.a i) (s.X i))

lemma base_wall (ι : Type) [Finite ι] :
    ((P.rep c.M).wall ι).Cover ∧ ((P.rep c.M).wall ι).Triangle := by
  have h : Traces (blown ι w S.A.N.unit).D ((P.rep c.M).wall ι)
      (fun A => (c.lens A.tile S.A.N.unit).hom) := by
    refine traces fun p A B e => ?_
    rw [TileRep.wall_run _ _ e, blown_wall w _ _ e]
    exact c.natural ..
  have i := traces_iso (fun A => c.lens A.tile S.A.N.unit) h
  exact ⟨i.1 (blown_valid ι w S.A.N.unit).toBase.sys.cover,
    i.2 ((blown_valid ι w S.A.N.unit).triangle rfl)⟩

omit [SlotAPI] in
lemma motion (ι : Type) [Finite ι] {d e : P.S.Obj} (f : d ⟶ₚ e) :
    Traces ((P.rep (front c.M d)).wall ι) ((P.rep (front c.M e)).wall ι)
      (fun A => c.M.map (f ⊗ₘₚ P.S.id (P.gen A.tile))) := by
  refine traces fun p A B h => ?_
  rw [TileRep.wall_run _ _ h, TileRep.wall_run _ _ h]
  exact model_sq c.M (swap f (P.genMap (Tile.wall p h))).symm

public theorem good (cmp : Comparison (S.R E)) : Good P c.M 1 where
  valid := {
    vol a := (c.vol_atom a _).trans (by rw [atomVol, TensorVol.vol_unit, mul_one, one_mul])
    cover ι _ := (c.base_wall ι).1 }
  triangle ι _ := (c.base_wall ι).2
  coeff_rank := c.coeff_rank
  append := c.append (fun {d e} f a => by
    refine (cmp ((c.front_valid d).sys a.ι) ((c.front_valid e).sys a.ι)
      (fun A => c.M.map (f ⊗ₘₚ P.S.id (P.gen A.tile)))
      (WallAct.intertwine_lift.mpr (fun p A B => (c.motion a.ι f p A B).w)) a.A).trans ?_
    refine congrArg (· * _) ((c.dummy_rk a.ι f S.A.N.unit).trans ?_)
    rw [TensorVol.vol_unit, mul_one])

end Rank

/-- Transport the sum of sliced packets to the model. -/
def picture (s : P.Sheet d) : Paint P (front c.M d) where
  Y A b t v g x := toDual (((slotFun S E b t).map (c.screen s A.tile).symm.hom).map
    (ofDual ((roll _ w s).Y A b t v g x)))

lemma picture_valid [SlotAPI] (s : P.Sheet d)
    (hs : ∀ i, (s.a i).A.PD ∧ (s.a i).A.IsDiag)
    (ι : Type) [Finite ι] :
    ((c.picture s).system ι).Valid .full (c.M.obj d).vol K := by
  have h : (roll ι w s).Valid .full (c.M.obj d).vol K := by
    rw [c.volume s]
    exact PacketSys.Valid.pi (w.valid ι).nonneg
      (fun i => plate_valid ι w _ (hs i).1 (hs i).2 _)
  exact h.iso (fun A => (c.screen s A.tile).symm)
    (fun p A B => (c.screen_motion ι s p A B).vinv.w)
    (fun A b t v g x => rfl)

lemma slot_eval {α : Type} [Finite α] (U : α → (S.R E).Obj) (i : α) (b t) :
    (slotFun S E b t).map (eval U i) =
      eval (fun j => (slotFun S E b t).obj (U j)) i := by
  change ((eval U i).rf.slot b t).fiber = _
  rw [rf_eval]
  rfl

lemma picture_proj (s : P.Sheet d) (A : Herm ι ℚ) (i : s.I) (b t v g x) :
    ((slotFun S E b t).map (eval _ i ∘ₒ (c.screen s A.tile).hom)).map
        (ofDual ((c.picture s).Y A b t v g x)) ≤
      ofDual ((plate ι w (s.a i) (s.X i)).Y A b t v g x) := by
  unfold picture
  dsimp only [ofDual_toDual]
  rw [← Hom.comp_map, ← AddFun.map_comp, Hom.assoc]
  rw [Iso.hom_symm_comp, Hom.comp_id, slot_eval]
  exact Hom.map_le.mpr fun _ h => h i

variable {a a' r : Tile ℚ}

structure Lamp (a : Tile ℚ) where
  v : Col a.ι
  hv : v.Allowed
  len : ℝ
  eqn : a.A.PD → length a.A v = len

def Lamp.left (l : Lamp r) (a : Tile ℚ) : Lamp (a.block r) where
  v := l.v.pad .inr
  hv := l.hv.pad _
  len := l.len
  eqn h := by
    obtain ⟨ha,hr⟩ := Herm.pd_block_iff.mp h
    rw [← l.eqn hr]
    exact congrArg (fun x : ℚ => (x : ℝ)) ((Herm.Slice.ok_blockInr ha).span_col r.A l.v)

variable (b : Box) (t : ℝ) (q : Shutter)
  {X X' : S.A.N.Obj}

lemma edge_respects (w : SymPacket S E K) (f : a.Edge a') (v : Col a.ι) (g x) :
    ((slotFun S E b t).map (w.map f)).map (ofDual (w.Y a.A b t v g x)) ≤
      ofDual (w.Y a'.A b t (v.pad f.e.toEmbedding) g x) := by
  rw [SymWall.map_eq w.toSymWall f rfl, AddFun.map_comp, Hom.comp_map]
  refine le_trans (Hom.map_mono _ ?_) ((w.valid a'.ι).respects f.w _ _ b t _ g x)
  exact w.reindex_packet f.e rfl b t v g x

lemma scene_respects (w : SymPacket S E K) (f : a.Edge a') (u : X ⟶ₒ X')
    (v : Col a.ι) (g x) :
    ((slotFun S E b t).map ((scene w).map f u)).map
        (ofDual ((blown _ w X).Y a.A b t v g x)) ≤
      ofDual ((blown _ w X').Y a'.A b t (v.pad f.e.toEmbedding) g x) := by
  unfold blown
  change ((rfG _ (.slot b t)).map ((w.map f).rfTen u)).map _ ≤ _
  erw [PacketSys.amp_y_ofDual, PacketSys.amp_y_ofDual, rfG_rfTen, Hom.map_tens]
  exact Cut.tens_mono (edge_respects b t w f v g x) le_top

def beam (w : SymPacket S E K) (l : Lamp a) (X : S.A.N.Obj) :=
  q.project l.len ((blown _ w X).Y a.A b t l.v)

variable [SlotAPI]

lemma lamp_ok (w : SymPacket S E K) (l : Lamp a) (X : S.A.N.Obj) :
    Shutter.OK l.len ((blown _ w X).Y a.A b t l.v) :=
  Shutter.OK.packet (blown_valid _ w X).toBase a.A b t l.v
    (PktMode.column_full.mpr l.hv) (fun h => l.eqn (PktMode.pd_full.mp h))

lemma beam_nat (w : SymPacket S E K) (f : a.Edge a') (u : X ⟶ₒ X')
    (l : Lamp a) (l' : Lamp a') (hv : l.v.pad f.e.toEmbedding = l'.v)
    (he : l.len = l'.len) :
    Sq (beam b t q w l X) (beam b t q w l' X')
      ((slotFun S E b t).map ((scene w).map f u))
      ((slotFun S E b t).map ((scene w).map f u)) := by
  unfold beam
  rw [he]
  have h := lamp_ok b t w l X
  rw [he] at h
  exact ⟨(q.natural h (lamp_ok b t w l' X') _ (fun g x => by
    rw [← hv]
    exact scene_respects b t w f u l.v g x)).symm⟩

/-- A projector on a trailing tile, extended as a transformation in the spectator. -/
structure Ray (l : Lamp r) where
  source : CommutesOn P c.M r.A b t
  trace (a : Tile ℚ) (X : S.A.N.Obj) :
    Sq (beam b t q w (l.left a) X) (source.app (P.atom a X))
      ((slotFun S E b t).map (c.view a r X).hom)
      ((slotFun S E b t).map (c.view a r X).hom)

lemma get_ray (l : Lamp r) : Nonempty (c.Ray b t q l) := by
  let F := slotFun S E b t
  let M := (rear c.M (P.gen r)).post F
  let n (a X) := beam b t q w (l.left a) X
  let j (a X) := F.mapIso (c.view a r X)
  let z (a X) := (j a X).hom ∘ₒ n a X ∘ₒ (j a X).symm.hom
  have hz (a X) : Sq (n a X) (z a X) (j a X).hom (j a X).hom :=
    ⟨by simp only [z, Hom.assoc, Iso.symm_hom_comp, Hom.comp_id]⟩
  obtain ⟨source,h⟩ := c.free.liftTrans M M z (by
    intro a a' X X' f u
    have hj := (c.view_nat f r.id u).map F
    rw [P.gen_id] at hj
    let k := F.map ((scene w).map (f.block r.id) u)
    have hj' : Sq (j a X).hom (j a' X').hom k (M.map (P.map f u)) := hj
    have hn : Sq (n a X) (n a' X') k k :=
      beam_nat b t q w _ _ _ _ (by
        dsimp only [Lamp.left]
        rw [Col.pad_pad]; rfl) rfl
    refine (Sq.of_left ?_ (hz a X) (j a X).surjective).w
    rw [← hj'.w]
    exact hn.horiz (hz a' X'))
  exact ⟨⟨source, fun a X => by rw [h]; exact hz ..⟩⟩

namespace Ray
variable {c b t q} {l : Lamp r} (R : c.Ray b t q l)

abbrev model (c : Camera P w) (b t) (r : Tile ℚ) :=
  (rear c.M (P.gen r)).post (slotFun S E b t)

def app (d : P.S.Obj) : (model c b t r).obj d ⟶ₒ (model c b t r).obj d :=
  R.source.app d

omit [SlotAPI] in
lemma natural {d e : P.S.Obj} (f : d ⟶ₚ e) :
    Sq (R.app d) (R.app e) ((model c b t r).map f) ((model c b t r).map f) :=
  ⟨R.source.naturality f⟩

omit [SlotAPI] in
lemma assoc_surj (b t) (w : SymPacket S E K) (a u r : Tile ℚ) (X : S.A.N.Obj) :
    Function.Surjective ((slotFun S E b t).map
      ((scene w).map (Tile.assoc a u r) X.id)) := by
  let e := w.reindex _ (Tile.assoc_width a.A u.A r.A)
  change Function.Surjective ((slotFun S E b t).map
    ((w.map (Tile.perm ((a.block u).block r) (a.block (u.block r))
      _ (Tile.assoc_width a.A u.A r.A))).rfTen X.id))
  rw [SymWall.map_perm]
  exact ((slotFun S E b t).mapIso (e.rfTen (.refl X))).surjective

abbrev after (c : Camera P w) (b t) (u r : Tile ℚ) :=
  (model c b t r).pre (P.S.tensRight (P.gen u))

def rotate (c : Camera P w) (b t) (u r : Tile ℚ) (d : P.S.Obj) :
    (model c b t (u.block r)).obj d ⟶ₒ (after c b t u r).obj d :=
  turn P c.M d u.A r.A b t

lemma rotate_atom (u : Tile ℚ) (U : c.Ray b t q (l.left u)) (a : Tile ℚ) (X : S.A.N.Obj) :
    Sq (U.app (P.atom a X)) (R.app (P.atom a X ⊗ₚ P.gen u))
      (rotate c b t u r (P.atom a X)) (rotate c b t u r (P.atom a X)) := by
  have h := (beam_nat b t q w (Tile.assoc a u r) X.id
    (l.left (a.block u)) ((l.left u).left a) (by
      dsimp only [Lamp.left]
      rw [Col.pad_pad, Col.pad_pad]
      rfl) rfl).horiz (U.trace a X)
  let F := slotFun S E b t
  refine Sq.of_left ?_ h ((F.mapIso (c.view a (u.block r) X)).surjective.comp
    (assoc_surj b t w a u r X))
  unfold rotate turn
  erw [← F.map_comp, ← F.map_comp, c.view_assoc, F.map_comp]
  exact (R.trace (a.block u) X).horiz (R.natural (P.split a u X).hom)

lemma rotates (u : Tile ℚ) (U : c.Ray b t q (l.left u)) (d : P.S.Obj) :
    Sq (U.app d) (R.app (d ⊗ₚ P.gen u)) (rotate c b t u r d) (rotate c b t u r d) := by
  obtain ⟨s⟩ := c.free.sheet d
  let F := model c b t (u.block r)
  let G := after c b t u r
  refine ⟨proj_ext G s.bip (fun i => ?_)⟩
  let a := P.atom (s.a i) (s.X i)
  let f : d ⟶ₚ a := s.bip.proj i
  have rot : Sq (F.map f) (G.map f) (rotate c b t u r d) (rotate c b t u r a) :=
    (model_sq c.M (reassoc_nat (P.genSplit u r) f).symm).map (slotFun S E b t)
  have nat : Sq (R.app (d ⊗ₚ P.gen u)) (R.app (a ⊗ₚ P.gen u)) (G.map f) (G.map f) :=
    R.natural _
  rw [nat.flip.w_assoc, rot.w, rot.w_assoc]
  exact ((U.natural f).horiz (R.rotate_atom u U _ _)).w

lemma visible (s : P.Sheet d) (hs : ∀ i, (s.a i).A.PD ∧ (s.a i).A.IsDiag)
    (hr : r.A.PD) :
    R.app d = (c.picture s).eye r.A l.v b t q := by
  let p := c.picture s
  have hok : Shutter.OK l.len (p.Y r.A b t l.v) :=
    Shutter.OK.packet (c.picture_valid s hs _).toBase r.A b t l.v
      (PktMode.column_full.mpr l.hv) (fun _ => l.eqn hr)
  unfold Paint.eye
  rw [l.eqn hr]
  let F := slotFun S E b t
  refine proj_ext (model c b t r) s.bip (fun i => ?_)
  rw [← (R.natural (s.bip.proj i)).w]
  let a := s.a i
  let X := s.X i
  let j := F.map (eval _ i ∘ₒ (c.screen s r).hom)
  have h : Sq (q.project l.len (p.Y r.A b t l.v))
      (beam b t q w (l.left a) X) j j :=
    ⟨(q.natural hok (lamp_ok b t w (l.left a) X) j
      (fun g x => c.picture_proj s r.A i b t l.v g x)).symm⟩
  have h := h.horiz (R.trace a X)
  unfold j at h
  erw [← F.map_comp, c.eval_screen, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp] at h
  exact h.w

end Ray

public theorem lighting (hd : P.Diagonal d) :
    ∃ p : Paint P (front c.M d), Light p S.k.N.toScalars K := by
  obtain ⟨s,h⟩ := hd
  have hs (i) : (s.a i).A.PD ∧ (s.a i).A.IsDiag := by
    obtain ⟨_,ha,e⟩ := h i
    rw [e]
    exact ⟨Herm.pd_diag_iff.mpr ha, Herm.isDiag_diag _⟩
  refine ⟨c.picture s, (fun A => c.scalar d A.tile), c.picture_valid s hs, ?_⟩
  intro _ _ B hr v hv b t q
  let l : Lamp B.tile := ⟨v,hv,length B v, fun _ => rfl⟩
  obtain ⟨R⟩ := c.get_ray b t q l
  refine ⟨R.source,R.visible s hs hr,?_⟩
  intro _ _ A ha
  obtain ⟨U⟩ := c.get_ray b t q (l.left A.tile)
  have g := R.rotates A.tile U d
  rw [U.visible s hs (Herm.pd_block_iff.mpr ⟨ha,hr⟩)] at g
  exact g

end OAI.NumberTheory.BSD.C06.Marked.Camera
