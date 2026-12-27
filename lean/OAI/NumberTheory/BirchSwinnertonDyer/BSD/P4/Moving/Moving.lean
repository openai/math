module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Pluck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.RestrictionAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.TestRow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
# Moving legs in gauge pictures

Take integral verticals from Pluck, read them on representing objects.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving

open P2 Realization P3 SharedCat Log _root_.CategoryTheory CategoryTheory
open Mask.Test Bead Active

section
universe h
variable {C D E H : Type*} [Category.{h} C] [Preadditive C] [Category.{h} D] [Preadditive D]
  [Category.{h} E] [Preadditive E] [Category.{h} H] [Preadditive H]
  {F : C ⥤ E} {G : D ⥤ H} {P : C ⥤ D} {L : E ⥤ H}
  [F.Additive] [G.Additive] [P.Additive] [L.Additive]

private lemma cast_reader (e : F ⋙ L ≅ P ⋙ G)
    {X : Obj C} {Y : Obj D} (i : (Obj.change P).obj X ≅ Y)
    {x : C} (r : RepBy X x) :
    ((Channel.change e).cast i).Reads (Link.rep ⟨e.app x⟩)
      (r.change F).iso.hom (((r.change P).pre i.symm).change G).iso.hom := by
  apply Channel.rep_read
  change _ = i.hom ≫ i.inv ≫ _
  rw [i.hom_inv_id_assoc]
  rfl

private lemma change_reader
    {X Y : Obj E} {X' Y' : Obj H}
    {u : Link (Obj.change L) X X'} {v : Link (Obj.change L) Y Y'}
    {x y} {x' y'} {r : RepBy X x} {s : RepBy Y y}
    {r' : RepBy X' x'} {s' : RepBy Y' y'}
    {a : Link L x x'} {b : Link L y y'}
    (ru : u.Reads a.rep r.iso.hom r'.iso.hom)
    (sv : v.Reads b.rep s.iso.hom s'.iso.hom)
    {f f'} (h : u.Reads v f f')
    {g'} (k : a.Reads b (r.send s f) g') :
    r'.Rel s' f' g' := by
  have j := h.comp sv
  rw [(r.rel_send s f).hom] at j
  exact j.unique (ru.comp (Link.rep_reads.mpr k))

private lemma gauge_peer
    {X Y : Obj C} {x y} (r : RepBy X x) (s : RepBy Y y) (f : X ⟶ Y) :
    (r.change (F ⋙ L)).Rel (s.change (F ⋙ L))
      ((Obj.change (F ⋙ L)).map f)
      (L.map (Viewer.peer (r.change F) (s.change F) f)) := by
  rw [Viewer.peer, r.change_send]
  exact (r.rel_send s f).change (F ⋙ L)

private lemma normal_move
    {Y Y' : Obj E} {x y y' z}
    {s : RepBy Y y} {s' : RepBy Y' y'}
    (e : x ≅ z) {j : z ⟶ z}
    {f : (reps E).obj z ⟶ Y} {f' : (reps E).obj z ⟶ Y'}
    {a : x ⟶ y} {a' : x ⟶ y'}
    (r : f ≫ s.iso.hom = (reps E).map e.inv ≫ (reps E).map a)
    (r' : f' ≫ s'.iso.hom = (reps E).map e.inv ≫ (reps E).map a')
    {g} (h : f ≫ g = (reps E).map j ≫ f') :
    a ≫ s.send s' g = (e.hom ≫ j ≫ e.inv) ≫ a' := by
  rw [← cancel_epi e.inv,Category.assoc,e.inv_hom_id_assoc,Category.assoc]
  apply (reps E).map_injective
  simp only [Functor.map_comp]
  rw [← Category.assoc,← r,Category.assoc,← (s.rel_send s' g).hom,
    ← Category.assoc,h,Category.assoc,r']

end

open WX.Box
variable {C : Context} (i : C.model.axes) (U : C.R.sat.C) (b : Power)
  {A : Finset ℝ} {s s' : Spec} {w w' : Wrd Unit}

private abbrev raw (s : Spec) (w : Wrd Unit) := (s.on C i).word w 1

private abbrev harp (w) (s : Spec) :
    RepBy (seat i U w s) ((C.R.gauge U 0).obj (raw i s w)) :=
  (boxRep C s w 1).change (pick (hub C) i U)

private abbrev day (s : Spec) : (s.on C i).Day := ⟨b.p,b.n⟩

private abbrev flute (w) (s : Spec) :
    RepBy (tuner i U b w s) ((C.R.gauge U b.m).obj (raw i s w)) :=
  (lampRep (Active.s (hub C) i b) (tray_solid ..) (boxRep C s w 1)).change
    ((Active.s (hub C) i b).forget ⋙ C.R.gaugeFin U _)

private lemma reads_harp (w) (s : Spec) :
    (chord i U b w s).Reads (C.R.gaugeLink U b.m (raw i s w)).rep
      (harp i U w s).iso.hom (flute i U b w s).iso.hom :=
  cast_reader (G := (Active.s (hub C) i b).forget ⋙ C.R.gaugeFin U _)
    (stripIso (hub C) i U b)
    (transfer (x := box C s w 1) (Active.s (hub C) i b) (tray_solid ..)) (boxRep C s w 1)

variable {i U}
private abbrev emit (f : seat i U w s ⟶ seat i U w' s') :=
  (harp ..).send (harp ..) f

private lemma down (f : seat i U w s ⟶ seat i U w' s') :
    (flute ..).Rel (flute ..) (tap b f) (Cast.down b.p b.n (emit f)) :=
  change_reader (reads_harp ..) (reads_harp ..) (Link.reads ..)
    (C.R.gaugeLink_down U b.m (emit f))

variable (i U)

private lemma gate (s : Spec) :
    enter i U s ≫ (harp i U 1 s).iso.hom =
      (reps _).map (C.R.gaugeUnit U 0).inv ≫
        (reps _).map ((C.R.gauge U 0).map (s.on C i).restriction) := by
  rw [restriction,restriction_access]
  let r := (hub C).unitRep (.clear _)
  let F := pick (hub C) i U
  change (((reps _).map _ ≫ (r.change F).iso.inv) ≫
    (Obj.change F).map (restrictionDesk C s 1)) ≫ _ = _
  erw [Category.assoc,Category.assoc,((r.rel_send (boxRep C s 1 1) _).change F).hom,
    Iso.inv_hom_id_assoc]
  rfl

variable {i U} {t : Mask.Test C.R A U}

private lemma Normal.fits {f : seat i U 1 s ⟶ seat i U 1 s'} (h : Normal t f) :
    FitsNom t (s.on C i) (s'.on C i) (emit f) :=
  normal_move _ (gate ..) (gate ..) h

section
variable {R : Realization} {p : Nat.Primes} {U : R.sat.C}
  {X Y Z T : Raw R.A} {a : X.finite p ⟶ Z.finite p}

private lemma floor {n e} (h : R.TestF p n a e) :
    ∃ A : X.fint p ⟶ Z.fint p, A.toF = a :=
  Columns.lift_hom _ _ (fun i j => ⟨⟨_, h.over i j⟩, rfl⟩)

private lemma floor_gauge {n e} (h : R.TestF p n a e)
    {A : X.fint p ⟶ Z.fint p} (eA : A.toF = a) :
    R.fgauge U p n A = (R.gaugeFin U _).map e := by
  subst a
  apply fgauge_eq
  ext i j
  exact h.at_entry h.over _ _

private lemma traces {f : R.Cast U X Y} {g : R.Cast U Z T}
    {b : Y.finite p ⟶ T.finite p} {m : ℕ} (hm : 0 < m)
    (h : ∀ n, ∃ A B, R.TestF p n (m • a) A ∧ R.TestF p n (m • b) B ∧
      (R.gaugeFin U _).map A ≫ Cast.down p n g =
        Cast.down p n f ≫ (R.gaugeFin U _).map B) :
    Traces p f g a b := by
  obtain ⟨_,_,ha,hb,_⟩ := h 0
  obtain ⟨A,hA⟩ := floor ha
  obtain ⟨B,hB⟩ := floor hb
  refine ⟨m,hm,A,B,hA,hB,fun n => ?_⟩
  obtain ⟨_,_,i,j,k⟩ := h n
  rw [floor_gauge i hA, floor_gauge j hB]
  exact k.symm

end

variable (i U) (s : Spec) (L : Letter)

private abbrev hammer (u : L.ι → Brume b.p) :=
  (Γmap (keyRow (watch i b) (moored i b s) L s.hi u)).app (zero i b)

private abbrev ring (u : L.ι → Brume b.p) :
    (C.R.trialF b.p b.n).obj (raw i s (icon L s.hi)) ⟶
      (C.R.trialF b.p b.n).obj (raw i s 1) :=
  ((day i b s).beadView _ 1).peer ((day i b s).beadView _ 1)
    (hammer i b s L u)

private lemma ring_rel (u : L.ι → Brume b.p) :
    (flute ..).Rel (flute ..) (strike i U b s L s.hi u)
      ((C.R.gaugeFin U b.m).map (ring i b s L u)) := by
  unfold ring Day.beadView
  rw [lamp_eq,lamp_eq]
  exact gauge_peer (F := (Active.s (hub C) i b).forget) (L := C.R.gaugeFin U _) _ _ _

variable {i U s}

private lemma rings {f : seat i U 1 s ⟶ seat i U 1 s'}
    {g : seat i U (icon L s.hi) s ⟶ seat i U (icon L s'.hi) s'}
    {u u'}
    (h : strike i U b s L s.hi u ≫ tap b f =
      tap b g ≫ strike i U b s' L s'.hi u') :
    (C.R.gaugeFin U b.m).map (ring i b s L u) ≫ Cast.down b.p b.n (emit f) =
      Cast.down b.p b.n (emit g) ≫ (C.R.gaugeFin U b.m).map (ring i b s' L u') := by
  refine ((ring_rel ..).comp (down ..)).unique ?_
  rw [h]
  exact (down ..).comp (ring_rel ..)

variable (i) (V : Primary)

private lemma testD (m : ℕ) {v u}
    (h : Vapor.RepRow V s.lo s.hi 1 s.hi (m • v) u) :
    C.R.TestF b.p b.n (m • ((s.on C i).jetD V b.p).row v) (ring i b s (.plus V) u) := by
  erw [← map_nsmul ((s.on C i).jetD V b.p).rowLinear m v]
  exact (day i b s).test_jetD 1 V _ _ h

private lemma testN (m : ℕ) {v u}
    (h : Vapor.RepCol V s.lo s.hi 1 s.hi (m • v) u) :
    C.R.TestF b.p b.n (m • ((s.on C i).jetN V b.p).row (Module.Dual.eval ℚ_[b.p] _ v))
      (ring i b s (.minus V) u) := by
  erw [← map_nsmul ((s.on C i).jetN V b.p).rowLinear m (Module.Dual.eval ℚ_[b.p] _ v),
    ← map_nsmul (Module.Dual.eval ℚ_[b.p] _) m v]
  exact (day i b s).test_jetN 1 V _ _ h

public theorem movesD (t : Mask.Test C.R A U)
    (i : C.model.axes) (hi : realAxis i ∈ A) : MovesD V t i := by
  intro s s' fits
  have a : Beam t (hub C) i := ⟨fun _ => hi⟩
  obtain ⟨f,g,k,r⟩ := pluckD a fits V le_rfl fits.wing
  refine ⟨emit f,emit g,k.fits,fun p v => ?_⟩
  obtain ⟨k,⟨u,hu⟩,⟨u',hu'⟩⟩ := ((Vapor.eventually_repRow V s.lo s.hi 1 s.hi v).and
    (Vapor.eventually_repRow V s'.lo s'.hi 1 s'.hi v)).exists
  refine traces (pow_pos p.prop.pos k) (fun n => ?_)
  let b : Power := ⟨p,n⟩
  exact ⟨_,_,testD i b V _ hu,testD i b V _ hu',rings b _ (r b hu hu')⟩

public theorem movesN (t : Mask.Test C.R A U)
    (i : C.model.axes) (hi : realAxis i ∈ A) : MovesN V t i := by
  intro s s' fits
  have a : Beam t (hub C) i := ⟨fun _ => hi⟩
  obtain ⟨f,g,k,r⟩ := pluckN a fits V fits.2.le
  refine ⟨emit f,emit g,k.fits,fun p v => ?_⟩
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℚ_[p] _).surjective v
  obtain ⟨k,⟨u,hu⟩,⟨u',hu'⟩⟩ := ((Vapor.eventually_repCol V s.lo s.hi 1 s.hi v).and
    (Vapor.eventually_repCol V s'.lo s'.hi 1 s'.hi v)).exists
  refine traces (pow_pos p.prop.pos k) (fun n => ?_)
  let b : Power := ⟨p,n⟩
  exact ⟨_,_,testN i b V _ hu,testN i b V _ hu',rings b _ (r b hu hu')⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving
