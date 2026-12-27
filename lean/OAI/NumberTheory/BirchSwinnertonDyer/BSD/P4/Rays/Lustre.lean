module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Reticle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Flicker


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
open _root_.CategoryTheory CategoryTheory P2 SharedCat Time BSD.Bound Log Depth RankCat
open scoped Cut

variable {C : Context} {W : WX C}
variable (e : Crossing W) (w : W.α → Wrd W.I)

/-- Grid slides can be assembled jointly at the given twist and precision. -/
def Select (b : W.T) (g : W.α → Ticks) (z : W.α → Set ℤ) (N : W.α → ℝ) : Prop :=
  ∀ a, let X := (e.trayAt w a).slot
    ∀ {R} (t : Snap X b R), ∃ (read : R ⟶ R) (s : W.α → Slide), ∀ i,
      (s i).Fits (e.p i) (g i) (z i) (N i) ∧
      read.raw i = (t.photo t (flame X e.x e.y (s i).tile (s i).s)).raw i

structure SpotMark (s t : Set ℝ) {A B Q : Raw C.R.A} (a : A ⟶ Q) (f g : A ⟶ B) : Prop where
  neg : s ⊆ tᶜ → Divides a f
  pos : s ⊆ t → Divides a (f-g)

lemma dist_divides {A B Q : Raw C.R.A} {a : A ⟶ Q} {f g : A ⟶ B} {ε} (l : rk a ≤ ε)
    (h : Divides a (f-g)) : dist f g ≤ ε := by
  obtain ⟨_,e⟩ := h
  rw [dist_eq_rk, ← e]
  exact (rk_comp_le_left ..).trans l

/-- Shrink tests with common divisor (factor through this arrow). -/
def BoxTrial (u : W.α → Set ℝ) (ε : W.α → ℝ)
    {U V : W.Box} (h : U.Refines V) {R S : W.vp}
    (r : RepBy U.sec R) (s : RepBy V.sec S) (H : R ⟶ S) : Prop :=
  ∀ i, ∃ Q, ∃ a : R.raw i ⟶ Q, rk a ≤ ε i ∧
  ∀ {Y} (k : V.Refines Y) {T} (t : RepBy Y.sec T)
    (q : Cut W.S), q.val ≤ e.p → LegTwist.edgeCut e.x e.y q ∈ Y.ps →
    SpotMark (q.val i).times (u i) a
       (H.raw i ≫ (s.send t k.hom).raw i) ((r.send s h.hom).raw i ≫ (s.send t k.hom).raw i)

def dimly {I : Type} (b : Budget I) (c : ℝ) (N : I → ℝ) (i : I) : ℝ :=
  Real.exp (c * b.u i - 2 * |N i| / 3)

/-- A nested coupon. -/
structure Lustre {d b : W.T} (h : ((e.tray w).box d).Refines ((e.tray w).box b))
    {A B : W.α → Dress C}
    (r : ((e.tray w).box d).Captures A) (s : ((e.tray w).box b).Captures B)
    (g : W.α → Ticks) (z : W.α → Set ℤ) (N ε : W.α → ℝ) (H : r.vp ⟶ s.vp) : Prop where
  test : BoxTrial e (fun i => (g i).bin ⁻¹' z i) ε h r.rep s.rep H
  sees (i) : Image e w (d:=d) (c:=b) (g i) (z i) (N i) (r.sees i) (s.sees i) (H.raw i)
  stable (i) {c} (j : ((e.tray w).box b).Refines ((e.tray w).box c)) {D}
    (n : ((e.tray w).box c).Captures D)
    {q : ℝ} (k : |N i| ≤ |q|) {f : (A i).raw ⟶ (D i).raw}
    (see : Image e w (d:=d) (c:=c) (g i) (z i) q (r.sees i) (n.sees i) f) :
    dist (H.raw i ≫ (s.rep.send n.rep j.hom).raw i) f ≤ ε i

namespace Lustre

variable {e w}
    {X Y : Night W} {d b : W.T} {R S T Z : W.vp}

variable {g : W.α → Ticks} {z : W.α → Set ℤ} {N : W.α → ℝ}

private lemma floats (loss : ExpLin W.b.u (fun i => (g i).loss)) (sh : Shoal e X) (d) :
    ∃ c, ∀ i, ∃ v Z,
      Slice e i (g i) (N i) v ∧ Nonempty (Time.Float X d (e.seamCut v) Z) ∧
      C.R.rankA.raw (𝟙 (Z.raw i)) ≤ dimly W.b c N i := by
  obtain ⟨B,_,h⟩ := sh d
  obtain ⟨c,p,k⟩ := Lin.const_mul B
    ((Lin.const _ 1).add ((Lin.refl _).abs.add loss.ell))
  refine ⟨2*c,fun i => ?_⟩
  obtain ⟨_,_,s,u,a⟩ := h i (g i) (N i)
  refine ⟨_,_,s,u,?_⟩
  rw [dimly,Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  refine a.trans (Real.exp_le_exp.mpr (((le_abs_self _).trans (k i)).trans ?_))
  rw [abs_of_pos (W.b.u_pos _)]
  nlinarith [W.b.one_le_u i]

private lemma sat_dead {p : Cut W.T} {δ : W.T} (k : Sat X Y δ)
    (kill : QSlot.Killed Y p) (h : d + δ ≤ b)
    {K} (y : K ⟶ (Γ X).obj d) (hy : Behind X p y) :
    y ≫ k.Γ.app d b h = 0 := by
  refine hy (k.app d b h) ?_
  have z : d - p + δ ≤ b - p := by rw [sub_add_eq_add_sub]; exact sub_le_sub_right h _
  rw [Block, QSlot.inc, k.pre, ← k.post z (homOfLE (sub_le_self b p.2))]
  exact (congrArg (_ ≫ ·) (kill b)).trans Limits.comp_zero

private lemma float_le {p : Cut W.T} {i : W.α} {ε : ℝ}
    (u : Time.Float X d p Z) (low : C.R.rankA.raw (𝟙 (Z.raw i)) ≤ ε)
    (r : Snap X d R) :
    rk ((u.send r).raw i) ≤ ε := by
  rw [C.R.rankA_raw] at low
  rw [← Category.comp_id ((u.send r).raw i)]
  exact (rk_comp_le_right ..).trans low

/-- Every discrepancy zero behind the gap is cheap. -/
private lemma cheap {p : Cut W.T} {i : W.α}
    (u : Time.Float X d p Z)
    (r : Snap X d R) {L : Obj W.vp} (s : RepBy L S)
    {f g : (Γ X).obj d ⟶ L}
    (h : ∀ ⦃K⦄ (x : K ⟶ (Γ X).obj d), Behind X p x → x ≫ (f - g) = 0) :
    Divides ((u.send r).raw i) ((r.send s f).raw i - (r.send s g).raw i) := by
  obtain ⟨j,eq⟩ := u.divides r s h
  rw [← VP.Hom.raw_sub, ← r.send_sub, ← eq]
  exact ⟨_,rfl⟩

variable {A B : W.α → Dress C}
    (hw : W.Valid w) (h : ((e.tray w).box d).Refines ((e.tray w).box b))
    (r : ((e.tray w).box d).Captures A) (s : ((e.tray w).box b).Captures B)

include hw

private lemma of_image {H : r.vp ⟶ s.vp}
    (see : ∀ i, Image e w (d:=d) (c:=b) (g i) (z i) (N i) (r.sees i) (s.sees i) (H.raw i))
    {f} (ticket : e.Ticket f g N) (pay : d + e.pay f ≤ b)
    {ε : W.α → ℝ}
    (float : ∀ i, ∃ v Z, Slice e i (g i) (N i) v ∧
      Nonempty (Time.Float (e.tray w).slot d (e.seamCut v) Z) ∧
      C.R.rankA.raw (𝟙 (Z.raw i)) ≤ ε i) :
    Lustre e w h r s g z N ε H where
  sees := see
  stable i _ j _ n _ k _ see' := by
    obtain ⟨_,_,slice,⟨u⟩,low⟩ := float i
    obtain ⟨_,fit,F,a,eq⟩ := see i
    obtain ⟨_,fit',_,a',rfl⟩ := see'
    obtain ⟨_,_,key,_⟩ := slice.shows ticket fit
    rw [← r.send_raw s] at eq
    rw [← r.send_raw n,← eq,← VP.Hom.raw_comp,← RepBy.send_comp,j.hom_map]
    refine dist_divides (float_le u low r.rep) (cheap u r.rep n.rep ?_)
    exact fun _ => a.agree hw key pay (key.finer slice k fit fit') a' _
  test := by
    intro i
    obtain ⟨_,_,slice,⟨u⟩,low⟩ := float i
    refine ⟨_,_,float_le u low r.rep, ?_⟩
    intro Y j T n q le kill
    obtain ⟨_,fit,F,a,eq⟩ := see i
    obtain ⟨_,_,key,left,right⟩ := slice.shows ticket fit
    rw [← r.send_raw s] at eq
    rw [← eq, ← VP.Hom.raw_comp, ← VP.Hom.raw_comp, ← RepBy.send_comp,
      ← RepBy.send_comp,h.hom_map]
    let α := homOfLE h.d
    have dead {K} (y : K ⟶ (e.scroll w).obj b) (hy : Behind _ (e.seamCut q) y) :
        y ≫ j.hom = 0 := sat_dead j.sends.sat (QSlot.killed _ kill) _ y hy
    constructor
    · intro miss
      rw [← sub_zero ((r.rep.send n _).raw i), ← show ((r.rep.send n 0).raw i) = 0 from
        by rw [RepBy.send_zero]; rfl]
      refine cheap u r.rep n (fun _ x hx => ?_)
      obtain ⟨_,_,hl,hr,H⟩ := key.clutch.fork hw x hx α pay
      rw [sub_zero, ← Category.assoc, a.value hw key α (𝟙 _) _ hl hr H,
        (e.scroll w).map_id,Category.comp_id]
      exact dead _ (hr.mono (key.contain le (left q miss)))
    · intro miss
      refine cheap u r.rep n (fun _ x hx => ?_)
      obtain ⟨_,_,hl,hr,H⟩ := key.clutch.fork hw x hx α pay
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc x,
        a.value hw key α (𝟙 _) _ hl hr H,H,Preadditive.add_comp,
        dead _ (hl.mono (key.flip.contain le (right q (by rwa [compl_compl])))),
        (e.scroll w).map_id,Category.comp_id,zero_add,sub_self]

/-- The finite-precision seam cutter. -/
lemma build (cover : ∀ z : W.I, z = e.x ∨ z = e.y)
    (loss : ExpLin W.b.u (fun i => (g i).loss))
    (select : Select e w b g z N)
    {f} (ticket : e.Ticket f g N)
    (pay : d + e.pay f ≤ b) :
    ∃ c H, Lustre e w h r s g z N (dimly W.b c N) H := by
  obtain ⟨c,float⟩ := floats loss (e.shoal hw) d
  obtain ⟨a,p⟩ := (e.two_post hw cover ((e.tray w).box b).d s.rep.represented).exists
  obtain ⟨T,t,⟨⟨⟨j,ret⟩⟩⟩⟩ := post_snap p s.rep
  -- Write b in box syntax for fast defeq.
  change Select _ _ (((e.tray w).box b).d) _ _ _ at select
  let m := e.markG w (.clear _) a
  obtain ⟨read,slides,eq⟩ := select a (R := T) t
  let inc := (e.scroll w).map (homOfLE h.d)
  let mark := (Γmap m).app ((e.tray w).box b).d
  refine ⟨c,r.rep.send s.rep inc ≫ s.rep.send t mark ≫ read ≫ j,
      of_image hw h r s (fun i => ?_) ticket pay float⟩
  refine ⟨_, (eq i).1, _, ⟨homOfLE h.d,a,t.back s.rep j,(s.rep.send_inj s.rep).mp ?_,rfl⟩, ?_⟩
  · rw [RepBy.send_comp _ t,t.send_back,RepBy.send_id]
    unfold Snap.photo at ret
    exact ret
  · rw [← r.send_raw s,RepBy.send_comp _ s.rep,RepBy.send_comp _ t,
      RepBy.send_comp _ t,t.send_back]
    simp only [VP.Hom.raw_comp,(eq i).2]
    dsimp only [WX.Tray.box, Snap.photo, inc, m, mark]

end Lustre

/-- Odd-bin test at a fine precision `N`, using only
exp(O(|N|)) times a polynomial in the mesh for the number
of tile cells. Even very small mesh is fine. -/
lemma Select.odd {e : Crossing W} {w b} {g : W.α → Ticks} {N : W.α → ℝ}
    (hw : W.Valid w) (width : ExpLin W.b.u (fun i => (g i).h))
    (cost : ScaledModerate W.b.v W.b.T (fun i => Real.exp |N i|)) :
    Select e w b g (fun _ => {n | Odd n}) N := by
  intro a X R t
  let tile i := (g i).two (N i)
  have fit : ScaledModerate W.b.v W.b.T (fun i => (tile i).count) := by
    refine (((((cost.mul (.const _ _ 20000)).mul
      ((W.b.scaledModerate_of_expLin width).max (.const _ _ 1))).add (.const _ _ 1)).mul
      (.const _ _ 2))).of_le' (fun i => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (g i).two_count (N i)
  have x := (Bright.crossing e hw a (.inl rfl)).flickers
  have y := (Bright.crossing e hw a (.inr rfl)).flickers
  obtain ⟨read,eq⟩ := x.assemble y t tile (fun i => (tile i).lit)
    ((fit.mul fit).congr (by simp [Tile.Cell,Tile.Mark]))
  exact ⟨read,_,fun i => ⟨Slide.fits_lit ..,eq i⟩⟩

section
open Ribbon

/-! Placement of a one-spoke ribbon in a two-axis window. -/

/-- A one-spoke ribbon. -/
structure Duo (x : Ribbon) (i : ℝ) : Prop where
  leaves : x.leaves = {i}

lemma Duo.mem {x : Ribbon} {i} (h : Duo x i) : i ∈ x.leaves := by simp [h.leaves]

/-- Two-axis placement, root y and leaf x. -/
structure Jig (W : WX C) where
  x : W.I
  y : W.I
  lt : x < y
  cover (z) : z = x ∨ z = y

namespace Jig
variable (a : Jig W)

lemma ne : a.x ≠ a.y := a.lt.ne

abbrev pose : W.Pose := ⟨a.y,[a.x],by simp [a.ne.symm]⟩

abbrev leaf (i) := W.k i a.x

variable {Y : W.α → Ribbon} (hy : a.pose.Lays Y)
include hy

lemma leaves (i) : (Y i).leaves = {a.leaf i} := by
  rw [← hy.leaves]
  exact Finset.map_singleton _ _

lemma mem (i) : a.leaf i ∈ (Y i).leaves := by simp [a.leaves hy]

end Jig

variable {I : Type}

/-- Data to choose a two-axis window. -/
structure Board (C : Context) (b : Budget I) (X : I → Ribbon) (j : I → ℝ) : Prop where
  duo (i) : Duo (X i) (j i)
  solo (i) : (X i).axes C ⊆ (X i).star.face
  ctrl : Ribbon.Ctrl C b.u X
  weight : b.Light ∨ ∀ i, (X i).coeff.length = 0

namespace Board
variable {b : Budget I} {X : I → Ribbon} {j : I → ℝ} (d : Board C b X j)

def axes (d : Board C b X j) (i : I) : Bool ↪ ℝ :=
  let h := ((X i).mem_leaves.mp (d.duo i).mem).2
  ⟨fun t => cond t (X i).star.root (j i), by
    rintro (_|_) (_|_) e <;> first | rfl | exact (h e).elim | exact (h e.symm).elim⟩

lemma range (i) : Set.range (d.axes i) = (X i).axes C := by
  refine Set.Subset.antisymm ?_ ((d.solo i).trans ?_)
  · rintro _ ⟨(_|_),rfl⟩
    · exact .inl ((X i).mem_leaves.mp (d.duo i).mem).1
    · exact (X i).root_live _
  · intro z e
    by_cases h : z = (X i).star.root
    · exact ⟨true,h.symm⟩
    · exact ⟨false, (Finset.mem_singleton.mp
        ((d.duo i).leaves ▸ (X i).mem_leaves.mpr ⟨e,h⟩)).symm⟩

@[instance_reducible] def win (d : Board C b X j) : WX C where
  α := I
  I := Bool
  b := b
  B i := C.model.block (d.axes i)
  allows i := C.model.allows_block fun _ => (d.ctrl.valid i).subset ((d.range i).le ⟨_,rfl⟩)

abbrev jig : Jig d.win where
  x := false
  y := true
  lt := Bool.false_lt_true
  cover := by rintro (_|_); exact .inl rfl; exact .inr rfl

lemma lays : d.jig.pose.Lays X where
  ctrl := d.ctrl
  weight := d.weight
  axes i := (d.range i).ge
  root _ := rfl
  leaves i := (Finset.map_singleton _ _).trans (d.duo i).leaves.symm

lemma support (i) : d.win.support i = C.model.spread ((X i).axes C) :=
  congrArg C.model.spread (d.range i)

end Board

namespace Jig
variable (j : Jig W) {X Y : W.α → Ribbon} (hx : j.pose.Lays X) (hy : j.pose.Lays Y)

lemma inPose : j.x ∈ j.pose.leaves :=
  Finset.mem_singleton_self _

abbrev spoke (X : W.α → Ribbon) (i : W.α) : Spoke := (X i).star.spoke (j.leaf i)

def crossing (hx : j.pose.Lays X) : Crossing W where
  x := j.x
  y := j.y
  ne := j.ne
  p := hx.seam j.x
  nonneg := hx.seam_nonneg j.x
  short := (hx.geo.edge _).short

include hx

lemma ctrl : Spoke.Ctrl W.b.u (j.spoke X) := hx.spoke j.inPose

lemma profile (i) : (j.crossing hx).p i = (j.spoke X i).seam :=
  hx.seam_apply j.inPose _

lemma times (i) : ((j.crossing hx).p i).times = (j.spoke X i).times := by
  rw [profile]
  ext t
  refine exists_congr fun g => ?_
  exact Iff.of_eq (congrArg ((0:ℝ) < ·) (((j.ctrl hx).valid i).apply ⟨t,g⟩))

variable (sh : ∀ i, (X i).Shrink (Y i))

include hy sh in
lemma smaller : (j.crossing hy).p ≤ (j.crossing hx).p := by
  intro i
  rw [profile,profile]
  exact (((j.ctrl hy).valid i).profile_le ((j.ctrl hx).valid i)).mpr
    ((sh i).spoke _ (j.mem hx i))

include hy sh in
lemma refines : hx.wireBox.Refines hy.wireBox := by
  refine ⟨rfl,.of_le ?_ (hx.twist_eq hy.toSample (fun i => (sh i).base)).le ?_⟩
  · change j.pose.word X = j.pose.word Y
    funext i; simp [WX.Pose.word, (sh i).coeff]
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := hx.mem_ps.mp hp
    exact ⟨_, hy.cut_mem ha, hy.cut_le hx ha ha
      (fun i => (sh i).root.symm) (fun i => (sh i).spoke _ ((hx.mem_leaves ..).mpr ha))⟩

variable {a : W.Cap}

abbrev top (ha : hx.wireBox.High a) (i) :
    ((X i).wide C).High (a i) := (hx.records.high a).mp ha i

end Jig
end

/-! The nesting comparison, via a transaction moving a single precision index. -/

namespace Jig

variable (j : Jig W) {X : W.α → Ribbon} (hx : j.pose.Lays X)
    {a b : W.Cap}

abbrev Medal (ha : hx.wireBox.High a) (hb : hx.wireBox.High b) (ab : a ≤ b)
    (g : W.α → Ticks) (z : W.α → Set ℤ) (N ε : W.α → ℝ)
    (H : hx.records.E a ha ⟶ hx.records.E b hb) :=
  Lustre (j.crossing hx) (j.pose.word X) (hx.wireBox.refinesE ab)
    (hx.records.capturesE a ha) (hx.records.capturesE b hb)
    g z N ε H

def Menu (z : W.α → Set ℤ) (N : W.α → ℝ) : Prop :=
  ∀ (g : W.α → Ticks), ExpLin W.b.u (fun i => (g i).h) → ∀ b,
    Select (j.crossing hx) (j.pose.word X) (hx.wireBox.boxE b).d g z N

lemma odd_menu {N} (cost : ScaledModerate W.b.v W.b.T (fun i => Real.exp |N i|)) :
    j.Menu hx (fun _ => {n | Odd n}) N :=
  fun _ width _ => Select.odd hx.valid_word width cost

lemma medal {g : W.α → Ticks} {z N} (menu : j.Menu hx z N)
    (width : ExpLin W.b.u (fun i => (g i).h))
    (loss : ExpLin W.b.u (fun i => (g i).loss)) {v : W.Cap}
    (fare : ∀ i, Fare ((j.crossing hx).p i) (|N i| + (g i).loss) (v i))
    (ha : hx.wireBox.High a) (hb : hx.wireBox.High (a+v)) (ab : a ≤ a+v) :
    ∃ c H, j.Medal hx ha hb ab g z N (dimly W.b c N) H := by
  let e := j.crossing hx
  let u : Cut W.P := ⟨v.uniform, fun i => (fare i).uniform_nonneg⟩
  have pay : e.Ticket u g N := fun i => ⟨_,le_rfl,fare i⟩
  have b : (hx.wireBox.boxE (a+v)).d = (hx.wireBox.boxE a).d + (e.pay u).val := by
    simp
    rw [← add_assoc]
    rfl
  exact Lustre.build hx.valid_word _ _ _ j.cover loss (menu g width _) pay b.ge

end Jig

namespace Board

variable {I J : Type} {z : Budget (I × J)} {X : I → Ribbon} {j : I → ℝ}
    (D : Board C z (fun p => X p.1) (fun p => j p.1))

private def move (s : I × J → J)
    (cost : (z.comp (fun p => (p.1,s p))).LinLe z) : D.win.Step D.win where
  r p := (p.1,s p)
  e := .refl _
  sub _ := .refl _
  linLe := cost

private lemma move_crossing (s cost) :
    (D.jig.crossing D.lays).step (move D s cost) = D.jig.crossing D.lays := by
  let u := move D s cost
  have h := D.lays.seam_step u D.jig.x
  have ext (e f : Crossing D.win) (hx : e.x = f.x) (hy : e.y = f.y) (hp : e.p = f.p) : e = f := by
    cases e; cases f; cases hx; cases hy; cases hp; rfl
  exact ext _ _ rfl rfl h.symm

variable {a : I → Wide.Pole (Place ℚ)} {ma : Wide.PoleCtrl z.u (fun p => a p.1)}
    {b : D.win.Cap}
    {ha : D.lays.wireBox.High ⟨_,ma⟩} {hb : D.lays.wireBox.High b}
    {ab : (⟨_,ma⟩ : D.win.Cap) ≤ b}
    {H : D.lays.records.E ⟨_,ma⟩ ha ⟶ D.lays.records.E b hb}
    {g : I → Ticks} {S : I → Set ℤ}
    {N ε : I × J → ℝ}
    (h : D.jig.Medal D.lays ha hb ab (fun p => g p.1) (fun p => S p.1) N ε H)
include h

private lemma moved (p : I × J) (s : I × J → J)
    (cost : (z.comp (fun q => (q.1,s q))).LinLe z)
    (le : ∀ q, b q ≤ b (q.1,s q)) (k : |N p| ≤ |N (p.1,s p)|) :
    dist (H.raw p ≫ ((X p.1).wide C).inc (D.jig.top D.lays hb p) (le p))
      (H.raw (p.1,s p)) ≤ ε p := by
  let u := move D s cost
  have : Nonempty D.win.α := ⟨p⟩
  have m := D.lays.matchWire_step u D.lays
  let n := D.lays.records.capturesE _ (m.high hb)
  have see := (h.sees (u.r p)).step u D.lays.valid_word D.lays.valid_word
    m.base.w (D.move_crossing s cost) (m.boxE ⟨_,ma⟩).d (m.boxE b).d
    ((D.lays.records.capturesE ⟨_,ma⟩ ha).sees p) (n.sees p)
  have inc : b ≤ u.ctrl b := le
  have d := h.stable p (D.lays.wireBox.refinesE inc) n k see
  erw [(D.lays.records.lifts_inc hb inc).eq p] at d
  exact d

/-- Transfer the reading at the higher precision to
the window containing the coarser cutter by moving a
single index. -/
lemma stable (light : z.Light) (i : I) (m n : J)
    (le : b (i,m) ≤ b (i,n)) (k : |N (i,m)| ≤ |N (i,n)|) :
    dist (H.raw (i,m) ≫ ((X i).wide C).inc (D.jig.top D.lays hb (i,m)) le)
      (H.raw (i,n)) ≤ ε (i,m) := by
  classical
  let s (q : I × J) := if q = (i,m) then n else q.2
  have ss : s (i,m) = n := ite_eq_left rfl
  have c : (z.comp (fun q => (q.1,s q))).LinLe z := by
    refine light.linLe_iff.mpr
      (((Lin.refl z.u).abs.max (.const _ |z.u (i,n)|)).of_le' (fun q => ?_))
    change |z.u (q.1,s q)| ≤ _
    unfold s
    split
    · subst q; exact le_max_right ..
    exact le_max_left ..
  have mono (q) : b q ≤ b (q.1,s q) := by
    unfold s
    split
    · subst q; exact le
    exact le_rfl
  revert le; rw [← ss]
  exact fun _ => D.moved h (i,m) s c mono (by simpa only [ss])

end Board
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
