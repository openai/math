module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Page
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Support

/-!
# Tempo interface

Economy of digit-arrow costs; input interface for twisting a pinned
ledger realized on finite bands. Also the central rotation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory Limits Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {A E : Type*} [Category* A] [Category* E] [Preadditive A] [Preadditive E]
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]

section Cost

variable {X Y Z : PropCat C}
omit [Linear ℝ C] [CostLinear ℝ C]

abbrev digitParam (n : ℕ) := ell (n : ℝ)

/-- Logarithmic-parameter, no-extra-weight bound. -/
def Affordable (f : ℕ → (X ⟶ Y)) : Prop :=
  PWt digitParam (fun _ => Label.basic) 0 (fun n => (f n).mat)

lemma Affordable.tame (x : Bit X) (h : Affordable (fun n => (x.bit n).asHom)) :
    Clock.Tame x := by
  refine ⟨Label.basic,Clock.ε_lt,fun _ => rfl,fun _ => rfl,?_⟩
  unfold Affordable at h
  have b (n) : (0 : ℕ → ℝ) n ≤ Clock.ε * n :=
    mul_nonneg Clock.ε_pos.le (Nat.cast_nonneg n)
  simpa using! (h.of_le b).preindex (Prod.snd : Unit × ℕ → ℕ)

/-- A test for tameness on the arithmetic side. -/
structure Duty (A : Type*) [Category* A] where
  cheap {X Y : A} : (ℕ → (X ⟶ Y)) → Prop

end Cost

section Scalar
variable (X : PMCat C)

/-- Central time exponential. -/
def stamp (t : ℝ) : X ⟶ X := (Clock.const X.seq.base.prop t).exp

lemma series_stamp (t : ℝ) :
    PMCat.series (stamp X t) = Formal.time X.seq.base.prop t :=
  Clock.series_exp_const _

lemma stamp_zero : stamp X 0 = 𝟙 _ := Clock.exp_const_zero

lemma stamp_add (s t : ℝ) : stamp X (s+t) = stamp X s ≫ stamp X t := by
  apply PMCat.series_ext
  rw [PMCat.series_comp,series_stamp,series_stamp,series_stamp,
    ← Formal.Exp_smul_one, ← Formal.Exp_smul_one, ← Formal.Exp_smul_one,
    add_comm s t,add_smul, Formal.Exp_add ((Commute.one_left _).smul_left t)]
  rfl

@[reassoc]
lemma stamp_natural {X Y : PMCat C} (t : ℝ) (f : X ⟶ Y) :
    stamp X t ≫ f = f ≫ stamp Y t := by
  apply PMCat.series_ext
  rw [PMCat.series_comp,PMCat.series_comp,series_stamp,series_stamp]
  exact Formal.time_natural t _

def scalar (l : ℝ) : Rotation X where
  rot w := stamp X (w*l)
  rot_zero := by simp [stamp_zero]
  rot_add a b := by rw [Int.cast_add,add_mul,stamp_add]

lemma scalar_one (l : ℝ) : (scalar X l).rot 1 = stamp X l := by simp [scalar]

end Scalar

section Stripe
omit [DecidableEq ι]

/-- Endpoint convention. Left-closed for spokes (terminating),
right-closed for the rebate (terminating expansion of positive phase). -/
inductive Edge | west | east

namespace Edge

def strip : Edge → ℝ → ℝ → Set ℝ
| west => Set.Ico
| east => Set.Ioc

variable (c : Edge) (d : ClockFace)

abbrev cell {n} (s : Fin n → Bool) := c.strip (d.lower s) (d.upper s)
abbrev field := c.strip d.lo d.hi

lemma box {n} (s : Fin n → Bool) : c.cell d s ⊆ d.box s := by
  cases c
  · exact Set.Ico_subset_Icc_self
  · exact Set.Ioc_subset_Icc_self

lemma meas {x y} : MeasurableSet (c.strip x y) := by
  cases c
  · exact measurableSet_Ico
  · exact measurableSet_Ioc

def mirror (d : ClockFace) : ClockFace := ⟨-d.hi,d.size⟩

open ClockFace

lemma mirror_cell {n} (s : Fin n → Bool) :
    (mirror d).lower (fun i => !s i) = - d.upper s ∧
    (mirror d).upper (fun i => !s i) = - d.lower s := by
  have step (m) : (mirror d).step m = d.step m := rfl
  induction n with
  | zero =>
    simp [mirror,hi,width]
  | succ n ih =>
    have h := (ih (fun i => s i.castSucc)).1
    unfold upper at *
    rw [lower_succ, lower_succ d, h, step]
    cases s (Fin.last n) <;> simp [d.step_succ] <;> constructor <;> ring

def digit : Edge → ℕ → ℝ → Bool
| west => d.digit
| east => fun n x => !(mirror d).digit n (-x)

lemma mem_cell {x : ℝ} {n} {s : Fin n → Bool} :
    x ∈ c.cell d s ↔ x ∈ c.field d ∧ ∀ i : Fin n, c.digit d i x = s i := by
  cases c
  · exact d.mem_cell
  have e : (mirror d).hi = -d.lo := by simp [mirror,hi,width]
  have l : (mirror d).lo = -d.hi := rfl
  have t := (mirror d).mem_cell (x := -x) (s := fun i => !s i)
  simp only [ClockFace.cell, (mirror_cell d s).1,(mirror_cell d s).2,
    Set.mem_Ico,neg_le_neg_iff,neg_lt_neg_iff,frame,e,l] at t
  have q : ∀ a b : Bool, (a = !b) ↔ (!a) = b := by decide
  exact and_comm.trans (t.trans (and_congr and_comm (forall_congr' fun _ => q _ _)))

end Edge

def stripe (c : Edge) (d : ClockFace) (n : ℕ) : Set ℝ :=
  {x | x ∈ c.field d ∧ c.digit d n x = true}

lemma stripe_cells (c : Edge) (d : ClockFace) (n) :
    stripe c d n =
      ⋃ s : {s : Fin (n+1) → Bool // s (Fin.last n) = true}, c.cell d s.1 := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · exact fun h => ⟨⟨fun i => c.digit d i x,h.2⟩,(c.mem_cell d).mpr ⟨h.1,fun _ => rfl⟩⟩
  · rintro ⟨⟨s,b⟩,a⟩
    rw [Edge.mem_cell] at a
    exact ⟨a.1,(a.2 (Fin.last n)).trans b⟩

lemma stripe_meas (c : Edge) (d : ClockFace) (n) : MeasurableSet (stripe c d n) := by
  rw [stripe_cells]
  exact .iUnion (fun _ => c.meas)

lemma stripe_sector {I : Finset ι} {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (c : Edge) (d : ClockFace) (n) :
    P4.IsSector I {t | t i - t j ∈ stripe c d n} := by
  change P4.IsSector I ((fun t => t i - t j) ⁻¹' stripe c d n)
  rw [stripe_cells,Set.preimage_iUnion]
  cases c
  · exact .iUnion (fun _ => .Ico hi hj _ _)
  · exact .iUnion (fun _ => .Ioc hi hj _ _)

/-- Symmetric, aligned frame: after the sign bit this is the
binary expansion from units 2^s greater than the period. -/
def frame (k : Schedule ι) : ClockFace :=
  let s := (ClockFace.findWidth (2*k.l)).choose
  ⟨-(2^s),s+1⟩

lemma frame_mem (c : Edge) {x : ℝ} (h : |x| ≤ 2*k.l) : x ∈ c.field (frame k) := by
  have r := (ClockFace.findWidth (2*k.l)).choose_spec.1
  obtain ⟨a,b⟩ := abs_le.mp h
  have l : (frame k).lo < x := lt_of_lt_of_le (neg_lt_neg r) a
  have u : x < (frame k).hi := by
    simp only [frame,ClockFace.hi,ClockFace.width,pow_succ]
    linarith
  cases c
  · exact ⟨l.le,u⟩
  · exact ⟨l,u.le⟩

/-- The observable to exponentiate after analytic realization:
negative relative phase. -/
abbrev Calendar.rebate {ι : Type} (k : Calendar ι) (i : ι) (r : k.Sky) : ℝ :=
  -k.theta i r

lemma Calendar.measurable_rebate {ι : Type} (k : Calendar ι) (i : ι) :
    Measurable (k.rebate i) := (k.measurable_theta i).neg

lemma rebate_frame (k : Schedule ι) (i r) : k.rebate i r ∈ Edge.east.field (frame k) := by
  apply frame_mem
  rw [Calendar.rebate, abs_neg, abs_of_nonneg (k.theta_mem i r).1]
  linarith [(k.theta_mem i r).1,(k.theta_mem i r).2]

end Stripe

variable (G : A ⥤ PropCat C) (L : Ledger k A)

abbrev castStatic := G ⋙ PMCat.static C

/-- Actual old-center clock on a turn. The coordinate frame need not
be canonical; it should contain actual old-minus-new times, and bits
of the clock should be the corresponding sector arrows. -/
structure Spoke (T : Venue k) (i : ι) (z : Clock (G.obj (L.star T))) : Prop where
  fits {r m} : k.Meets T.toAster m r →
    k.time m r i - k.time m r T.root ∈ z.face.frame
  bit (n) : (z.bits.bit n).asHom =
    G.map (L.cut T {t | t i - t T.root ∈ stripe .west z.face n})

/-- Analytic stepping on pinned venues.

* Realization of arithmetic digit cost.
* Steps use clock exponentials; supply clocks as in `Spoke`.
  This includes unchanged centers (constant clock possible).
-/
structure Tempo (σ : (L.map (castStatic G)).Steps) (d : Duty A) : Prop where
  budget {X Y : A} {f : ℕ → (X ⟶ Y)} : d.cheap f → Affordable (fun n => G.map (f n))
  step {S T} (t : L.admits S T) :
    ∃ z, Spoke G L T S.root z ∧ σ S T t = (castStatic G).map (L.step t) ≫ z.exp

/-- The ledger on analytic bands. -/
abbrev twirl (σ : (L.map (castStatic G)).Steps) :=
  (L.map (castStatic G)).reset σ

/-- Test passport on the venue part of the arithmetic page. -/
structure Glass (H : A ⥤ E) (d : Duty A) where
  page : Page L
  star (S) : MCut k.Sky (H.obj (L.star S))
  supported (S) : (star S).Supported (k.matchesOf S.toAster)
  sectors (S : Venue k) : S.Short → ∀ ⦃u⦄, P4.IsSector S.face u →
    H.map (L.cut S u) = (star S).cut (k.selected S.toAster ⁻¹' u)
  tile (S) {I} (i : I ⊆ k.active S.face) (c) :
    H.map ((page.star S).cut i c) = (star S).cut (k.region c)
  step {S T} (t : L.admits S T) {U} (h : k.On (k.active S.face) U) :
    (star S).cut U ≫ H.map (L.step t) = H.map (L.step t) ≫ (star T).cut U
  price (S : Venue k) (i : ι) (hi : i ∈ S.face) : ∃ f : ℕ → (L.star S ⟶ L.star S), d.cheap f ∧
    ∀ n, H.map (f n) = (star S).cut (k.rebate i ⁻¹' stripe .east (frame k) n)

namespace Glass
variable {L} {H : A ⥤ E} {d : Duty A} (g : Glass L H d)

structure Compatible (α : L.Operator) : Prop where
  page : g.page.Compatible α
  mask (S) : (g.star S).Twine (g.star S) (H.map (α.star S))

def frob : L.pin ⟶ L.pin := g.page.rot (Desk.reference k) 1

@[reassoc]
lemma commute {α} (h : g.Compatible α) : α.pin ≫ g.frob = g.frob ≫ α.pin :=
  h.page.commute _ _

end Glass

/-! ### Transferring clock-prefix calculations through tests -/

section Transfer

variable {D : Type*} [Category* D] [Preadditive D]
variable (H : A ⥤ E) (J : A ⥤ D)

/-- Same arrow in two realizations. -/
def Both {X Y : A} (f : H.obj X ⟶ H.obj Y) (p : J.obj X ⟶ J.obj Y) : Prop :=
  ∃ a, H.map a = f ∧ J.map a = p

namespace Both

variable {X Y Z : A}

omit [Preadditive A] [Preadditive D] [Preadditive E] in
lemma map (a : X ⟶ Y) : Both H J (H.map a) (J.map a) := ⟨a,rfl,rfl⟩

variable {H J}

section
omit [Preadditive A] [Preadditive D] [Preadditive E]

lemma id : Both H J (𝟙 (H.obj X)) (𝟙 (J.obj X)) :=
  ⟨𝟙 _,H.map_id _,J.map_id _⟩

lemma comp {f : H.obj X ⟶ H.obj Y} {g : H.obj Y ⟶ H.obj Z} {p q}
    (m : Both H J f p) (n : Both H J g q) : Both H J (f ≫ g) (p ≫ q) := by
  obtain ⟨a,rfl,rfl⟩ := m; obtain ⟨b,rfl,rfl⟩ := n
  exact ⟨_,H.map_comp a b,J.map_comp a b⟩

lemma eq [H.Faithful] {f g : H.obj X ⟶ H.obj Y} {p q}
    (m : Both H J f p) (n : Both H J g q) (e : f = g) : p = q := by
  obtain ⟨a,rfl,rfl⟩ := m; obtain ⟨b,rfl,rfl⟩ := n
  rw [H.map_injective e]

lemma comm [H.Faithful] {f g : H.obj X ⟶ H.obj X} {p q}
    (m : Both H J f p) (n : Both H J g q) (e : f ≫ g = g ≫ f) :
    p ≫ q = q ≫ p :=
  (m.comp n).eq (n.comp m) e

end

variable [H.Additive] [J.Additive]

lemma zero : Both H J (0 : H.obj X ⟶ H.obj Y) 0 :=
  ⟨0,by simp,by simp⟩

lemma sub {f g : H.obj X ⟶ H.obj Y} {p q}
    (m : Both H J f p) (n : Both H J g q) : Both H J (f-g) (p-q) := by
  obtain ⟨a,rfl,rfl⟩ := m; obtain ⟨b,rfl,rfl⟩ := n
  exact ⟨a-b,by simp,by simp⟩

end Both
end Transfer

variable (H : A ⥤ E) {Ω : Type*} [MeasurableSpace Ω] {X : A}

/-- Test bits described by a phase. -/
structure Reports (c : Edge) (M : MCut Ω (H.obj X)) (τ : Ω → ℝ)
    (x : Clock (G.obj X)) : Prop where
  meas : Measurable τ
  frame : M.cut (τ ⁻¹' c.field x.face) = 𝟙 _
  bit (n) :
    Both H G (M.cut (τ ⁻¹' stripe c x.face n)) (x.bits.bit n).asHom

namespace Reports

variable {G H} {M : MCut Ω (H.obj X)} {c r : Edge}
    {τ ν : Ω → ℝ} {x y : Clock (G.obj X)} (h : Reports G H c M τ x)
include h
omit [Linear ℝ C] [CostLinear ℝ C]

omit [Preadditive A] in
lemma sync [H.Faithful] (g : Reports G H r M ν y) : x.Sync y := fun i j =>
  (g.bit j).comm (h.bit i) (M.commute (g.meas (stripe_meas _ _ _)) (h.meas (stripe_meas _ _ _)))

omit [Preadditive A] in
lemma comm [H.Faithful] {f : H.obj X ⟶ H.obj X} {p}
    (w : Both H G f p) (t : M.Twine M f) (i) :
    (x.bits.bit i).asHom ≫ p = p ≫ (x.bits.bit i).asHom :=
  (h.bit i).comm w (t (h.meas (stripe_meas _ _ _)))

lemma cell [H.Additive] [G.Additive] {n} (s : Fin n → Bool) :
    Both H G (M.cut (τ ⁻¹' c.cell x.face s)) (x.cell s) := by
  induction n with
  | zero =>
    rw [show c.cell x.face s = c.field x.face from by
      simp [Edge.cell,Edge.field], h.frame, Clock.cell,Bit.cell_zero]
    exact Both.id
  | succ n ih =>
    let v i := s (Fin.castSucc i)
    let e := τ ⁻¹' stripe c x.face n
    have split :
        τ ⁻¹' c.cell x.face s =
        (if s (Fin.last n) then e else eᶜ) ∩ (τ ⁻¹' c.cell x.face v) := by
      ext r
      simp only [Set.mem_preimage,Set.mem_inter_iff,v,Edge.mem_cell]
      rw [Fin.forall_fin_succ']
      cases s (Fin.last n) <;> simp [e,stripe] <;> tauto
    have me : MeasurableSet e := h.meas (stripe_meas _ _ _)
    have mv : MeasurableSet (τ ⁻¹' c.cell x.face v) := h.meas c.meas
    rw [split, Clock.cell,Bit.cell_succ]
    cases s (Fin.last n)
    · rw [_root_.ite_eq_right (by decide), M.inter me.compl mv,M.compl me]
      exact (Both.id.sub (h.bit n)).comp (ih v)
    · rw [_root_.ite_eq_left rfl,M.inter me mv]
      exact (h.bit n).comp (ih v)

end Reports

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
