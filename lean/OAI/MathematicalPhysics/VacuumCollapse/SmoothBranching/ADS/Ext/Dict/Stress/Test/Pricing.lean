module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test.Ward

/-!
# Pricing the sectors

We give estimates on the coefficients and on the various Ward
terms, from the point of view of selling individual labels. The tree
sector stress is under good control already, but for the pair sectors
(which contribute with enhancement) this is only an initial bound.

* Proxy by plane-wave inputs and propagation of charges.
* The awkward term for `tilt`, an angular variation on derivative
  slots times the high frequency. Here we use the **exact** metric
  jet differentiation formulas.
* Transverse derivative of enhanced mixed stress.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Solo ZoomCalc
open scoped Classical Matrix

variable [Zoom] {σ : Type} [Fintype σ]

variable {t : Test σ} {I : Finset σ} {m : ℕ} {f g : t.R}

/-! ## Propagation -/

abbrev Rule (t : Test σ) := Bill σ t.R t.R

def bulk (P : Rule t) : Rule t where
  r J n := P.r J (100*n)
  mono a e := P.mono a (Nat.mul_le_mul_left _ e)
  add := P.add
  neg := P.neg
  mul h a b := by rw [Nat.mul_add]; exact P.mul h a b
  zero := P.zero
  one := P.one
  half := P.half

structure Standard (P : Rule t) : Prop where
  both : ∀ {m f g}, Both m f g → P.r ∅ m f g
  tiny : ∀ {I f}, Wide f → (∀ x, Price (t.c.N - t.W 1) (f x)) → P.r I 1 f 0

theorem Common.sold (h : Common m f) : Sold ∅ m f := h.tag.sold

def tagged (t : Test σ) : Rule t where
  r := Tag
  mono := Tag.mono
  add := Tag.add
  neg := Tag.neg
  mul := by
    intro dec _ _ _ _ _ _ _ _
    have e : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
    subst dec
    exact fun d h k => h.mul k d
  zero _ := Tag.zero
  one := (Both.fixed Price.one).tag
  half := (Both.fixed half_price).tag

theorem tagged_standard : Standard t.tagged where
  both := Both.tag
  tiny w p := Tag.tiny w (fun x => (p x).mono (by price [t.tariff.h_pos,t.tariff.h_lt_N]))

def sales (t : Test σ) : Rule t where
  r I m f _ := Sold I m f
  mono := Sold.mono
  add := Sold.add
  neg := Sold.neg
  mul := by
    intro dec _ _ _ _ _ _ _ _
    have e : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
    subst dec
    exact fun d h k => h.mul k d
  zero _ := Sold.zero
  one := (Both.fixed Price.one).tag.sold
  half := (Both.fixed half_price).tag.sold

def twins [ArcTheory] (t : Test σ) (i : σ) : Rule t where
  r := Twin i
  mono := Twin.mono
  add := Twin.add
  neg := Twin.neg
  mul := by
    intro dec _ _ _ _ _ _ _ _
    have e : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
    subst dec
    exact fun _ h k => h.mul k
  zero _ := Twin.zero
  one := (Both.fixed Price.one).twin i
  half := (Both.fixed half_price).twin i

theorem twins_standard [ArcTheory] (i) : Standard (t.twins i) where
  both b := b.twin i
  tiny w p := ⟨w, Follows.zero, fun x => by simpa using p x, fun _ _ _ => rfl⟩

/-! ## Plane comparison

We propagate from actual jets to plane-wave jets whenever there is
a standard rule comparing the order-zero pieces, and separately we
have control of actual jets compared to plane waves on *their own*
order-zero pieces.
-/

def symbol (t : Test σ) (I : Finset σ) (j : Fin 4) : t.R :=
  fun x => KC.I * t.b.total t.c I x.z j

def plane (t : Test σ) (I : Finset σ) (x : t.X) (y : KM) : Rod KC :=
  Rod.plane (fun j => t.symbol I j x) y

def replica (μ : t.R) (Y : t.X → Finset σ → KM) (x : t.X) : Coffer σ KC :=
  Coffer.wave KC.I (μ x) (t.b.mom t.c x.z) (Y x)

theorem replica_jet (μ : t.R) (Y x I) :
    (replica μ Y x).jet I = t.plane I x (Y x I) := by
  rw [replica, Coffer.wave_jet]
  refine Rod.ext rfl (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · exact smul_smul KC.I (t.b.total t.c I x.z i) (Y x I)
  · refine (smul_smul (KC.I ^ 2) (t.b.total t.c I x.z i * t.b.total t.c I x.z j) (Y x I)).trans ?_
    rw [pow_two, mul_mul_mul_comm KC.I]; rfl

structure Prepared (I : Finset σ) (r : t.X → Rod KC) : Prop where
  g : ∀ i j, Wide (fun x => (r x).g i j)
  dg : ∀ k i j, Wide (fun x => (r x).dg k i j)
  ddg : ∀ k l i j, Wide (fun x => (r x).ddg k l i j)
  near : ∀ x, Price (t.c.N - t.W 1) (r x - t.plane I x (r x).g)

section

variable {P : Rule t}

theorem Standard.adjust (h : Standard P) {g' : t.R}
    (w : Wide f) (w' : Wide g) (p : ∀ x, Price (t.c.N - t.W 1) (f x - g x))
    (k : P.r I m g g') (e : 1 ≤ m) : P.r I m f g' := by
  simpa using P.add (P.mono (h.tiny (w.sub w') p) e) k

variable [ArcTheory]

theorem symbol_ok (t : Test σ) (I j) : Gem 4 (t.symbol I j) :=
  (Both.fixed (a := KC.I) (m := 0) (by zprice [])).mul (t.total_ok I j)

theorem Prepared.rod (h : Standard P) {r : t.X → Rod KC} (a : Prepared I r)
    {y : t.X → KM} (e : P.mat I 1 (fun x => (r x).g) y) :
    P.HasRod I 9 r (fun x => t.plane I x (y x)) where
  g i j := P.mono (e i j) (by decide)
  dg k i j :=
    let d := t.symbol_ok I k
    P.mono (h.adjust (a.dg k i j) (d.common.wide.mul (a.g i j))
      (fun x => ((a.near x).snd.fst.apply k).entry i j)
      (P.mul_left (h.both d) (e i j)) (by decide)) (by decide)
  ddg k l i j :=
    let d := (t.symbol_ok I k).mul (t.symbol_ok I l)
    h.adjust (a.ddg k l i j) (d.common.wide.mul (a.g i j))
      (fun x => (((a.near x).snd.snd.apply k).apply l).entry i j)
      (P.mul_left (h.both d) (e i j)) (by decide)

end

theorem bulk_rod {P : Rule t} {r s : t.X → Rod KC}
    (h : P.HasRod I m r s) (e : m ≤ 300) :
    (bulk P).HasRod I 3 r s where
  g i j := P.mono (h.g i j) e
  dg k i j := P.mono (h.dg k i j) e
  ddg k l i j := P.mono (h.ddg k l i j) e

theorem Standard.input [FineTheory] [ArcTheory] {P : Rule t} (h : Standard P)
    {a : t.X → Coffer σ KC} {μ : t.R} {Y : t.X → Finset σ → KM}
    (root : ∀ x, (a x).root = t.c.bg x.z)
    (head : ∀ x, Y x ∅ = t.c.m x.z)
    (lam : ∀ x, (a x).Λ = t.scaleΛ)
    (vol : P.r ∅ 2 (fun x => (a x).μ) μ)
    (prep : ∀ I, Prepared I (fun x => (a x).jet I))
    (g : ∀ I, P.mat I 1 (fun x => ((a x).jet I).g) (fun x => Y x I))
    (L) : (bulk P).Input L a (replica μ Y) := by
  have head' (x) : (replica μ Y x).root = t.c.m x.z := by
    rw [← Coffer.jet_empty_g, replica_jet, head]; rfl
  constructor
  · simp only [lam]; exact P.mono (h.both t.Λ_ok) (by decide)
  · exact P.mono vol (by decide)
  · simp only [Coffer.di, root, head']
    exact P.mono (h.both t.di_ok) (by decide)
  · simp only [Coffer.di, root, head', inv_mul_cancel₀ (X.ready _).det,
      inv_mul_cancel₀ (X.model _).det]
    exact P.one
  · intro I _
    simp only [replica_jet]
    exact bulk_rod ((prep I).rod h (g I)) (by decide)

theorem fee (t : Test σ) (I : Finset σ) :
    100 * (200 + 15 * I.card) ≤ 10^5 := by
  have := (Finset.card_le_univ I).trans t.not_many
  omega

/-! ### Actual jets -/

namespace Prepared

theorem zero : Prepared I (fun _ : t.X => 0) where
  g _ _ := Wide.const 0
  dg _ _ _ := Wide.const 0
  ddg _ _ _ _ := Wide.const 0
  near x := by
    have : t.plane I x 0 = 0 :=
      Rod.ext rfl (funext fun _ => smul_zero _) (funext fun _ => funext fun _ => smul_zero _)
    rw [show Rod.g (R := KC) 0 = 0 from rfl, this, sub_zero]
    exact Price.zero

theorem smul {r : t.X → Rod KC} (a : Prepared I r)
    (w : Wide f) (p : ∀ x, Price 0 (f x)) :
    Prepared I (fun x => f x • r x) where
  g i j := w.mul (a.g i j)
  dg k i j := w.mul (a.dg k i j)
  ddg k l i j := w.mul (a.ddg k l i j)
  near x := by
    have e : t.plane I x (f x • r x).g = f x • t.plane I x (r x).g :=
      Rod.ext rfl
        (funext fun _ => smul_comm (t.symbol I _ x) _ _)
        (funext fun _ => funext fun _ => smul_comm (t.symbol I _ x * t.symbol I _ x) _ _)
    rw [e, ← smul_sub]
    simpa using (p x).smul (a.near x)

theorem line [RecipeTheory] [BuilderTheory] :
    Prepared I (fun x : t.X => x.l.jet t.c I x.z) := by
  have l (i) := (t.good i).receipt.jet I
  have w (i) r (hr : r ∈ (t.L i).window) z (hz : z ∈ t.A) :=
    (((t.good i).good hr).receipt.jet I).width (t.sub hz)
  exact {
    g := fun a b => Wide.line (fun k z => (k.jet t.c I z).g a b)
      (fun i => (l i).fst.entry a b)
      (fun i r hr z hz => hol_entry (w i r hr z hz).fst a b)
    dg := fun j a b => Wide.line (fun k z => (k.jet t.c I z).dg j a b)
      (fun i => ((l i).snd.fst.apply j).entry a b)
      (fun i r hr z hz => hol_entry ((w i r hr z hz).snd.fst.apply j) a b)
    ddg := fun j h a b => Wide.line (fun k z => (k.jet t.c I z).ddg j h a b)
      (fun i => (((l i).snd.snd.apply j).apply h).entry a b)
      (fun i r hr z hz => hol_entry (((w i r hr z hz).snd.snd.apply j).apply h) a b)
    near := fun x => (x.good.receipt.near I x.sub).mono (by price [t.tariff.w_pos])
  }

end Prepared

namespace Sector
variable (s : t.Sector)

theorem prepared [RecipeTheory] [BuilderTheory] (I) :
    Prepared I (fun x => (s.box x).jet I) := by
  simp only [box_jet, jet]
  by_cases e : s.keep I
  · simp only [ite_eq_left e]; exact .line
  · simp only [ite_eq_right e]; exact .zero

/-! ### Leading symbols -/

def backup (x : t.X) : KM :=
  match s with
  | tree => 0
  | pair i => t.predicted i x

def lead (x : t.X) (I : Finset σ) : KM :=
  if s.keep I then
    if I.card = 23 then s.backup x else x.l.build t.c t.b x.z I
  else 0

theorem lead_empty (x) : s.lead x ∅ = t.c.m x.z := by
  simp [lead, s.keep_empty, Line.build]

end Sector

theorem tree_lead (x : t.X) :
    t.tree.lead x = x.l.build t.c t.b x.z := by
  funext I
  by_cases k : t.tree.keep I
  · rw [Sector.lead, ite_eq_left k, ite_eq_right k.2]
  have a : 2 ≤ I.card ∧ Fintype.card σ ≤ I.card + 1 := by
    change ¬(_ ∧ _) at k
    by_cases u : I = Finset.univ
    · rw [u, Finset.card_univ]; exact ⟨t.large, by omega⟩
    · have : I.card = 23 := not_not.mp (fun n => k ⟨u,n⟩)
      have := t.not_many
      omega
  have n : I ∉ Tree.channel Finset.univ := by
    rintro ⟨_,l⟩; rw [Finset.card_univ] at l; omega
  rw [Sector.lead, ite_eq_right k, Line.build, Tree.build_eq]
  rw [ite_eq_right (by rintro rfl; simp at a), ite_eq_right (by omega), ite_eq_right n]

theorem small_lead (h : ¬t.Tx) (i : σ) (x : t.X) :
    (t.beam i).lead x = x.l.build t.c t.b x.z := by
  rw [← tree_lead]
  funext I
  rw [Sector.lead, Sector.lead]
  by_cases k : I = Finset.univ
  · rw [k, ite_eq_right (Sector.drop_full _), ite_eq_right (Sector.drop_full _)]
  have n : I.card ≠ 23 := by have := Finset.card_le_univ I; rw [two h] at this; omega
  rw [ite_eq_left (small_keep h i k), ite_eq_left (show t.tree.keep I from ⟨k,n⟩), ite_eq_right n, ite_eq_right n]

namespace Sector
variable (s : t.Sector)

abbrev guide : t.X → Coffer σ KC :=
  replica (fun x => t.c.ν x.z) s.lead

variable [ArcTheory] [IntegrationTheory] [GenericTheory]
  [FineTheory] [BuilderTheory] [Solo.Theory] [Tree.Theory]

theorem g_tag (I i j) : Tag I 1 (s.g I i j) (fun x => s.lead x I i j) := by
  by_cases k : s.keep I
  · simp only [g, entries, Matrix.of_apply, jet_keep k, Line.jet_g, lead, ite_eq_left k]
    by_cases e : I.card = 23
    · simp only [ite_eq_left e]
      cases s with
      | tree => exact False.elim (k.2 e)
      | pair l =>
        rcases k with rfl|rfl|rfl
        · simp at e
        · simp at e
        · have h : t.Tx := by rw [rest_card] at e; unfold Tx; omega
          exact echo_tag h l i j
    · simp only [ite_eq_right e]
      exact t.build_tag I i j (by rintro rfl; exact s.drop_full k) e
  rw [g_drop k]
  simp only [lead, ite_eq_right k]
  exact Tag.zero

theorem sold_g (I i j) : Sold I 1 (s.g I i j) := (s.g_tag I i j).sold

private theorem g_tagged (I) :
    t.tagged.mat I 1 (fun x => ((s.box x).jet I).g) (fun x => s.lead x I) := by
  simp only [box_jet]
  exact s.g_tag I

variable [RecipeTheory]

theorem guide_input (L) : (bulk t.tagged).Input L s.box s.guide :=
  tagged_standard.input s.root s.lead_empty (fun _ => rfl) t.μ_tag s.prepared s.g_tagged L

theorem jet_tagged (I) :
    t.tagged.HasRod I 9 (fun x => s.jet I x) (fun x => (s.guide x).jet I) := by
  simp only [← box_jet, guide, replica_jet]
  exact (s.prepared I).rod tagged_standard (s.g_tagged I)

theorem sold_dg (I k i j) : Sold I 9 (s.dg I k i j) :=
  Tag.sold ((s.jet_tagged I).dg k i j)

theorem sold_ddg (I k l i j) : Sold I 9 (fun x => (s.jet I x).ddg k l i j) :=
  Tag.sold ((s.jet_tagged I).ddg k l i j)

variable [FolioTheory]

theorem density_tag (I i j) :
    Tag I (10^5) (s.F I i j) (fun x => (s.guide x).density I i j) :=
  Tag.mono ((s.guide_input I).pay.density i j) (t.fee I)

theorem action_tag :
    Tag Finset.univ (10^5) s.action (fun x => (s.guide x).lagr Finset.univ) :=
  Tag.mono ((s.guide_input _).pay.lagr) (t.fee _)

theorem sold_F (I i j) : Sold I (10^5) (s.F I i j) :=
  (s.density_tag I i j).sold

theorem sold_volume : Sold Finset.univ (10^5) s.volume :=
  (Tag.mono ((s.guide_input _).pay.vol) (t.fee _)).sold

theorem sold_Q (i j) : Sold Finset.univ (10^5) (s.Q i j) :=
  (Tag.mono ((s.guide_input _).pay.mixed i j) (t.fee _)).sold

private theorem sell :
    (bulk t.sales).Output Finset.univ s.box s.guide
      (200 + 15 * (Finset.univ : Finset σ).card) := by
  have h := s.guide_input Finset.univ
  exact Bill.Input.pay {
    Λ := Tag.sold h.Λ
    μ := Tag.sold h.μ
    di := Tag.sold h.di
    unit := Tag.sold h.unit
    jet := fun I i => {
      g := fun _ _ => Tag.sold ((h.jet I i).g _ _)
      dg := fun _ _ _ => Tag.sold ((h.jet I i).dg _ _ _)
      ddg := fun _ _ _ _ => Tag.sold ((h.jet I i).ddg _ _ _ _)
    }
  }

theorem sold_flux (i k) : Sold Finset.univ (10^5) (s.flux i k) := by
  refine Sold.mono (s.sell.boundary (h := s.selected i) (h' := 0) ?_ k) (t.fee _)
  intro I _
  simp only [selected, Rod.make_part]
  by_cases e : i ∈ I
  · simp only [ite_eq_left e]
    exact {
      g := fun _ _ => (s.sold_g I _ _).mono (by decide)
      dg := fun _ _ _ => (s.sold_dg I _ _ _).mono (by decide)
      ddg := fun _ _ _ _ => (s.sold_ddg I _ _ _ _).mono (by decide)
    }
  · simp only [ite_eq_right e]
    constructor <;> intros <;> exact fun _ _ => Sold.zero

theorem sold_edge (N : KM) (h : ∀ i j, Sold ∅ 1 (t.constM N i j)) (k) :
    Sold Finset.univ (10^5) (s.edge N k) := by
  refine Sold.mono (s.sell.boundary (h := s.indices N) (h' := 0) ?_ k) (t.fee _)
  intro I _
  have entry (Y : t.X → KM) (a : ∀ i j, Sold I 9 (entries Y i j)) (i j) :
      Sold I 300 (fun x => EE.onIndices N (Y x) i j) := by
    have b := Sold.sum (s := Finset.univ) (fun k _ => (h k i).scale (a k j))
    have c := Sold.sum (s := Finset.univ) (fun k _ => (a i k).times (h k j))
    convert (b.add c).mono (n := 300) (by decide) using 1
    funext x
    simp only [EE.onIndices, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply, Finset.sum_apply]
    rfl
  simp only [indices, Rod.make_part]
  exact {
    g := entry (fun x => (s.jet I x).g) (fun i j => (s.sold_g I i j).mono (by decide))
    dg := fun k => entry (fun x => (s.jet I x).dg k) (s.sold_dg I k)
    ddg := fun k l => entry (fun x => (s.jet I x).ddg k l) (s.sold_ddg I k l)
  }

theorem sell_charge (N : KM)
    (h : (bulk t.sales).HasDir Finset.univ (s.slots N) 0) :
    Sold Finset.univ (10^5) (s.charge N) :=
  Sold.mono (s.sell.linLagr h) (t.fee _)

end Sector

/-! ## Transverse estimates with enhancement -/

namespace Recolor

/--
Change the phase convention to rephase the complementary field positively
by the full payment. Here `j` is any leaf other than the beam's distinguished
leaf `i`.
-/
def box (i j : σ) (x : t.X) : Coffer σ KC :=
  { ((t.beam i).box x) with
    rod := Rod.make fun I => if j ∈ I then t.rotor x • (t.beam i).jet I x
                             else (t.beam i).jet I x }

variable (i j : σ)

theorem jet (x : t.X) (I) :
    (box i j x).jet I = if j ∈ I then t.rotor x • (t.beam i).jet I x
                         else (t.beam i).jet I x :=
  Rod.make_part ..

theorem mixed [FolioTheory] (x : t.X) (a b) :
    (box i j x).mixed Finset.univ a b = t.rotor x * (t.beam i).Q a b x := by
  have h : ((t.beam i).box x).Rotation (box i j x) Finset.univ 1 1
      (fun k => if k = j then t.rotor x else 1) := {
    Λ := by rw [one_pow, one_mul]; rfl
    μ := (one_mul _).symm
    jet := fun I _ => by simp [jet, Sector.box_jet, ite_smul]
  }
  rw [h.facts.mixed]
  simp [Sector.Q, entries]

theorem root (x : t.X) : (box i j x).root = t.c.bg x.z := by
  rw [← Coffer.jet_empty_g, jet, ite_eq_right (Finset.notMem_empty _),
    ← Sector.box_jet, Coffer.jet_empty_g, Sector.root]

theorem prepared [RecipeTheory] [BuilderTheory] (I) :
    Prepared I (fun x : t.X => (box i j x).jet I) := by
  simp only [jet, ← Sector.box_jet]
  by_cases e : j ∈ I
  · simp only [ite_eq_left e]
    exact ((t.beam i).prepared I).smul t.rotor_wide (fun x => (rotor_exact x).price)
  · simp only [ite_eq_right e]; exact (t.beam i).prepared I

def target (x : t.X) (I : Finset σ) : KM :=
  if I = ∅ then t.c.m x.z else ((box i j x).jet I).g

variable [Solo.Theory] [ArcTheory]

theorem g_twin (h : t.Tx) (e : j ≠ i) (I) :
    (t.twins i).mat I 1 (fun x => ((box i j x).jet I).g) (fun x => target i j x I) := by
  intro a b
  simp only [target]
  by_cases z : I = ∅
  · subst I; simp only [Coffer.jet_empty_g, root, ↓reduceIte]
    exact (t.bg_ok a b).twin i
  simp only [ite_eq_right z, jet]
  by_cases k : (t.beam i).keep I
  · simp only [Sector.jet_keep k]
    rcases k with n | rfl | rfl
    · contradiction
    · simp only [Finset.mem_singleton, ite_eq_right e, Line.jet_g]
      have f := t.follows_y i a b
      exact ⟨f.raw.wide, f, by simp,
        fun _ x hx => by rw [edge_y h i x hx]; rfl⟩
    · simp only [ite_eq_left (show j ∈ rest i by simp [rest_eq, e])]
      have f := t.follows_opp i a b
      exact ⟨f.raw.wide, f, by simp, by simp [rest_eq]⟩
  · simp only [Sector.jet_drop k, smul_zero, ite_self]
    exact Twin.zero

end Recolor

theorem trans_Q [Solo.Theory] [ArcTheory] [RecipeTheory] [BuilderTheory]
    [FineTheory] [FolioTheory] [IntegrationTheory] [GenericTheory]
    (h : t.Tx) (i a b) {k} (hk : k ≠ 3) :
    Paid (10^5) (t.carrier * D k (t.rotor * (t.beam i).Q a b)) := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (t.band.proper_rest i).1
  have e : j ≠ i := by simpa [rest_eq] using hj
  have r := (twins_standard i).input (Recolor.root i j)
    (Y := Recolor.target i j) (fun _ => ite_eq_left rfl) (fun _ => rfl)
    ((t.μ_ok.twin i).mono (by decide)) (Recolor.prepared i j)
    (Recolor.g_twin i j h e) Finset.univ
  have s := r.pay.mixed a b
  simp only [Recolor.mixed] at s
  exact (Twin.mono s (t.fee _)).paid h (Finset.mem_univ _) hk

/-! ## Sharp transverse estimate

For a beam, even detuned, the jet is very accurate on its transverse
slots (those other than longitudinal s). We can exploit this to
charge angular variations.
-/

structure Transverse (t : Test σ) (p : Fin 4 → KC) (r : Rod KC) : Prop where
  dg : ∀ j, j ≠ 3 → Price (t.c.N + t.c.h) (r.dg j - (KC.I * p j) • r.g)
  ddg : ∀ j, j ≠ 3 → ∀ k,
    Price (t.c.N + t.c.h) (r.ddg j k - (KC.I * p j) • r.dg k)
  symm : ∀ j k, r.ddg j k = r.ddg k j

namespace Transverse

theorem zero (p) : Transverse t p 0 where
  dg j _ := by change Price _ ((0 : KM) - _ • 0); simp
  ddg j _ k := by change Price _ ((0 : KM) - _ • 0); simp
  symm _ _ := rfl

private theorem scale {p} {r : Rod KC} {a : KC} (pa : Price 0 a)
    (h : Transverse t p r) : Transverse t p (a • r) where
  dg j w := by
    change Price _ (a • r.dg j - (KC.I * p j) • a • r.g)
    rw [smul_comm _ a, ← smul_sub]
    simpa using pa.smul (h.dg j w)
  ddg j w k := by
    change Price _ (a • r.ddg j k - (KC.I * p j) • a • r.dg k)
    rw [smul_comm _ a, ← smul_sub]
    simpa using pa.smul (h.ddg j w k)
  symm j k := congrArg (a • ·) (h.symm j k)

variable [ArcTheory]

private theorem make (x : t.X) {p k} {r : K4 → Rod KC} (a : Line.PhaseJet t.c k r)
    (q : Quality t.c.D t.c.R t.c.w (-(10^30 * t.c.p)) r)
    (n : Price (2*t.c.N) (k x.z - p)) : Transverse t p (r x.z) := by
  have estimate (v : K4 → KM) (w : Width t.A t.c.R t.c.w v)
      (c : ∀ ⦃z⦄, z ∈ t.A → Price (-(10^30 * t.c.p)) (v z)) (j) (hj : j ≠ 3) :
      Price (t.c.N + t.c.h)
        ((KC.I * k x.z j) • v x.z + t.c.n⁻¹ • Cal.D j v x.z - (KC.I * p j) • v x.z) := by
    rw [add_sub_right_comm, ← sub_smul, ← mul_sub]
    refine Price.add (((show Price 0 KC.I by zprice []).mul (n.apply j)).smul (c x.hz) |>.mono ?_)
      ((t.inv_carrier.smul (w.price_D t.stable_w c x.hz j)).mono ?_)
    · price [t.tariff.hN,t.tariff.wh,t.tariff.p_lt_w,t.tariff.w_pos]
    · rw [rate, ite_eq_right hj]
      price [t.tariff.wh,t.tariff.p_lt_w,t.tariff.w_pos]
  refine ⟨fun j hj => ?_, fun j hj k => ?_, a.symm x.sub⟩
  · rw [a.dg x.sub]
    exact estimate _ (fun _ h => (q.width (t.sub h)).fst)
      (fun _ h => (q.price (t.sub h)).fst) j hj
  · rw [a.ddg x.sub]
    exact estimate _ (fun _ h => (q.width (t.sub h)).snd.fst.apply k)
      (fun _ h => (q.price (t.sub h)).snd.fst.apply k) j hj

variable [RecipeTheory] [BuilderTheory]

theorem singleton (x : t.X) (i : σ) :
    Transverse t (x.l.detune t.c t.b i x.z) ((t.beam i).jet {i} x) := by
  rw [Sector.jet_keep (t.beam_single i)]
  exact make x (x.good.exact.jet _) (x.good.receipt.jet _)
    (by rw [Line.kSum_singleton]; exact x.good.pitch.detune i x.sub)

theorem opposite (x : t.X) (i : σ) :
    Transverse t (-x.l.detune t.c t.b i x.z) ((t.beam i).jet (rest i) x) := by
  have n := x.good.pitch.detune i x.sub
  have u := make x (x.good.exact.jetOpp i) (x.good.receipt.jetOpp i)
    (p := -x.l.detune t.c t.b i x.z) (by simpa only [Pi.neg_apply, ← neg_sub'] using n.neg)
  have e := x.good.payment x.sub
  have a := scale (by simpa only [neg_zero] using e.inv.price) u
  rw [Line.jetOpp, inv_smul_smul₀ e.ne_zero] at a
  rwa [Sector.jet_keep (t.beam_rest i)]

end Transverse

omit [Zoom] in
theorem y_ne (a) : y a ≠ 3 := by fin_cases a <;> decide

theorem X.detune_y (x : t.X) (i : σ) (a) :
    x.l.detune t.c t.b i x.z (y a) = x.l.hz i * t.b.v i a := by fin_cases a <;> rfl

theorem beam_trans [ArcTheory] [RecipeTheory] [BuilderTheory] (x : t.X) (i : σ) (I) (a) :
    ∃ p, Transverse t p ((t.beam i).jet I x) ∧ p (y a) = t.b.v i a * p 0 := by
  by_cases k : (t.beam i).keep I
  · have e : x.l.detune t.c t.b i x.z 0 = x.l.hz i := mul_one _
    rcases k with rfl|rfl|rfl
    · rw [Sector.jet_keep ((t.beam i).keep_empty)]
      exact ⟨0, Transverse.make x (x.good.exact.jet _) (x.good.receipt.jet _)
        (by simp [Line.kSum]), (mul_zero _).symm⟩
    · exact ⟨_, Transverse.singleton x i, by rw [x.detune_y, e, mul_comm]⟩
    · exact ⟨_, Transverse.opposite x i,
        by rw [Pi.neg_apply, Pi.neg_apply, x.detune_y, e, mul_neg, mul_comm]⟩
  · rw [Sector.jet_drop k]
    exact ⟨0, Transverse.zero _, (mul_zero _).symm⟩

/-- Rank-one variation for tilting only along transverse directions
annihilated by the incoming and the complementary frequency. -/
def shear (t : Test σ) (i : σ) (a : Fin 2) (b : Fin 4) : KM :=
  Matrix.of fun j k => if k = b then
    (if j = y a then 1 else 0) - (if j = 0 then t.b.v i a else 0) else 0

theorem shear_common (t : Test σ) (i a b j k) :
    Common 1 (t.constM (t.shear i a b) j k) := by
  refine Common.const (a := t.shear i a b j k) ?_
  simp only [shear, Matrix.of_apply]
  split
  · refine Price.sub ?_ ?_
    · split
      · exact Price.one.mono (by price [t.tariff.p_pos])
      · exact Price.zero
    · split
      · exact ((t.band.v i).apply a).mono t.cheap
      · exact Price.zero
  · exact Price.zero

theorem shear_trace (t : Test σ) (i a b) (Q : Tree.M t.R) :
    (Q * t.constM (t.shear i a b)).trace =
      Q b (y a) - Q b 0 * t.velocity i a := by
  funext x
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply,
    constM, entries, shear, Matrix.of_apply, Pi.sub_apply, velocity]
  rw [Finset.sum_eq_single b]
  · simp [mul_sub, Finset.sum_sub_distrib]
  · intro k _ e; simp [e]
  · simp

private theorem shear_apply (t : Test σ) (i a b k) (v : Fin 4 → KM) :
    ∑ j, t.shear i a b j k • v j = if k = b then v (y a) - t.b.v i a • v 0 else 0 := by
  by_cases e : k = b <;> simp [shear, e, sub_smul, ite_smul, Finset.sum_sub_distrib]

private theorem shear_sell (i : σ) (a : Fin 2) (b k : Fin 4)
    (v : t.X → Fin 4 → KM) (u l : Fin 4)
    (w : ∀ j, Wide (fun x => v x j u l))
    (p : ∀ x, ∃ B : KM,
      Price (t.c.N + t.c.h) (v x 0 - B) ∧
      Price (t.c.N + t.c.h) (v x (y a) - t.b.v i a • B)) :
    Sold I 300 (fun x => t.c.n * (∑ j, t.shear i a b j k • v x j) u l) := by
  simp only [shear_apply]
  by_cases e : k = b
  · simp only [ite_eq_left e]
    refine Sold.tiny (t.carrier_wide.mul ((w _).sub ((Wide.const _).mul (w 0)))) (fun x => ?_)
    obtain ⟨B,p₀,py⟩ := p x
    have q := ((t.band.v i).apply a).smul p₀
    have r := (py.mono (show -t.c.g + _ ≤ _ by price [t.tariff.g_pos])).sub q
    rw [smul_sub, sub_sub_sub_cancel_right] at r
    exact (t.scene.n.price.mul (r.entry u l)).mono (by
      price [t.tariff.h_pos,t.tariff.g_lt_w,t.tariff.wh,t.tariff.w_pos])
  · simp only [ite_eq_right e, Matrix.zero_apply, mul_zero]
    exact Sold.zero

section

variable [ArcTheory] [RecipeTheory] [BuilderTheory]

private theorem shear_dir (t : Test σ) (i a b) :
    (bulk t.sales).HasDir Finset.univ ((t.beam i).slots (t.shear i a b)) 0 := by
  intro I _
  let r := (t.beam i).jet I
  have w : Prepared I r := by
    simpa only [Sector.box_jet] using (t.beam i).prepared I
  have freq (x : t.X) : ∃ p, Transverse t p (r x) ∧
      KC.I * p (y a) = t.b.v i a * (KC.I * p 0) := by
    obtain ⟨p,c,e⟩ := beam_trans x i I a
    exact ⟨_, c, by rw [e, mul_left_comm]⟩
  simp only [Sector.slots, Rod.make_part]
  constructor
  · intro u l
    change Sold I 300 (fun _ : t.X => t.c.n * 0)
    rw [mul_zero]
    exact Sold.zero
  · intro k u l
    refine shear_sell i a b k (fun x => (r x).dg) u l (fun j => w.dg j u l) ?_
    intro x
    obtain ⟨p,c,e⟩ := freq x
    exact ⟨_, c.dg 0 (by decide), by rw [smul_smul, ← e]; exact c.dg _ (y_ne a)⟩
  · intro k m u l
    change Sold I 300
      (fun x => t.c.n * EE.onSecond (t.shear i a b) (r x).ddg k m u l)
    simp only [EE.onSecond, Matrix.add_apply, mul_add]
    refine Sold.add
      (shear_sell i a b k (fun x j => (r x).ddg j m) u l (fun j => w.ddg j m u l) ?_)
      (shear_sell i a b m (fun x j => (r x).ddg k j) u l (fun j => w.ddg k j u l) ?_)
    · intro x
      obtain ⟨p,c,e⟩ := freq x
      exact ⟨_, c.ddg 0 (by decide) m, by rw [smul_smul, ← e]; exact c.ddg _ (y_ne a) m⟩
    · intro x
      obtain ⟨p,c,e⟩ := freq x
      rw [c.symm k 0, c.symm k (y a)]
      exact ⟨_, c.ddg 0 (by decide) k, by rw [smul_smul, ← e]; exact c.ddg _ (y_ne a) k⟩

variable [Solo.Theory] [Tree.Theory] [FineTheory] [IntegrationTheory] [GenericTheory]

def imaginary (t : Test σ) : t.R := fun _ => KC.I

theorem sold_singleton (t : Test σ) (i a u l) :
    Sold {i} 0 (t.carrier * ((t.beam i).dg {i} (y a) u l -
      t.imaginary * (t.hz i * t.velocity i a) * (t.beam i).g {i} u l)) := by
  refine Sold.tiny (t.carrier_wide.mul (((t.beam i).sold_dg ..).wide.sub
    (((Wide.const KC.I).mul ((t.sold_hz i).wide.mul (Wide.const _))).mul
      ((t.beam i).sold_g ..).wide))) (fun x => ?_)
  have p := (Transverse.singleton x i).dg _ (y_ne a)
  rw [x.detune_y] at p
  exact (t.scene.n.price.mul (p.entry u l)).mono (by price [t.tariff.h_pos])

theorem sold_charge [FolioTheory] (t : Test σ) (i a b) :
    Sold Finset.univ (10^5) ((t.beam i).charge (t.shear i a b)) :=
  (t.beam i).sell_charge _ (shear_dir t i a b)

end

theorem head_dg [RecipeTheory] [Cal.ZoomTheory] [ArcTheory]
    (s : t.Sector) (h : t.Tx) (a u l) (x : t.X) (hx : x.z ∈ t.U) :
    Price (3*t.c.N) (s.dg ∅ (y a) u l x) := by
  have st : t.c.Still x.z (y a) := by
    obtain ⟨_,z,e⟩ := (t.ruling h _).mp hx
    rw [← e]
    exact (t.side h x.i).rich.still (e.symm ▸ x.sub) (y_ne a)
  change Price _ ((s.jet ∅ x).dg _ _ _)
  have f : x.l.factor t.c ∅ x.z = 1 := by simp [Line.factor, Line.phase, Scene.enh]
  rw [Sector.jet_keep s.keep_empty, Line.jet, x.spot_bg, f, inv_one, one_smul]
  change Price _ (t.c.n⁻¹ * Cal.D (y a) (fun z => t.c.bg z u l) x.z)
  rw [deriv_entry (t.scene.bg.width.atZ x.sub)]
  exact (t.inv_carrier.mul (st.bg.entry u l)).mono (by price [])

/-! ## Recovery benefits

On any proper label we can sell the total density even multiplied
by two carriers. By the exact decomposition this gives some
improved charges on sector densities as well.
-/

section

variable [Solo.Theory] [FolioTheory] [Cal.ZoomTheory] [RecipeTheory]

private theorem recovery_price (h : t.strong) (u : I ≠ Finset.univ) (x : t.X) :
    Price (10^7 * t.c.N) (x.l.F t.c I x.z) := by
  by_cases z : I = ∅
  · rw [z, x.F_empty]
    exact ((t.quiet h).nom x.hz).mono (by price [t.tariff.N_pos])
  have a := Solo.Theory.recover x.good (t.quiet h) (t.flat h x.i x.r x.hr)
  exact (a.proper (proper_iff.mpr ⟨z,u⟩) x.hz).mono (by price [t.tariff.N_pos])

variable [BuilderTheory] [Tree.Theory] [FineTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem total_wide (t : Test σ) (I a b) : Wide (t.total I a b) := by
  by_cases p : t.Tx
  · rw [total_tx p, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
    exact (t.tree.sold_F ..).wide.add
      (t.carrier_wide.mul (Wide.sum (fun i _ => ((t.beam i).sold_F ..).wide)))
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by rw [two p]; decide)
    rw [total_small p i]
    exact ((t.beam i).sold_F ..).wide

theorem recovered (h : t.strong) (u : I ≠ Finset.univ) (a b) :
    Sold I 0 (t.carrier * t.carrier * t.total I a b) := by
  refine Sold.tiny ((t.carrier_wide.mul t.carrier_wide).mul (t.total_wide ..)) (fun x => ?_)
  have phase : Price 0 (x.phase I)⁻¹ := by simpa [X.phase] using (x.good.phase x.sub I).inv.price
  have e : (t.carrier * t.carrier * t.total I a b) x =
      (x.phase I)⁻¹ * x.l.F t.c I x.z a b := by
    rw [x.to_total, mul_comm _ (x.phase I), mul_assoc (x.phase I), pow_two,
      inv_mul_cancel_left₀ (x.phase_ne I)]; rfl
  rw [e]
  exact (phase.mul ((recovery_price h u x).entry a b)).mono
    (by price [t.tariff.N_pos,t.tariff.h_lt_N])

theorem recovered_once (h : t.strong) (u : I ≠ Finset.univ) (a b) :
    Sold I 0 (t.carrier * t.total I a b) := by
  have p := t.inv_common.sold.scale (recovered h u a b)
  rw [← mul_assoc, ← mul_assoc, mul_comm t.carrier⁻¹ t.carrier, carrier_inv, one_mul] at p
  exact p

theorem recovered_opposite (h : t.strong) (i a b) :
    Sold (rest i) (10^5) (t.carrier * (t.beam i).F (rest i) a b) := by
  have p := recovered_once h (t.band.proper_rest i).ne_univ a b
  by_cases k : t.Tx
  · have q := t.inv_common.sold.scale p
    rw [← mul_assoc, mul_comm t.carrier⁻¹ t.carrier, carrier_inv, one_mul, total_rest k, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at q
    simpa using (q.mono (n := 10^5) (by decide)).sub (t.tree.sold_F _ a b)
  rw [total_small k i] at p
  exact p.mono (by decide)

end

/-! ## Calibrations

Identify some of the proxies precisely. In a transaction we use
gauge independence of the action to read off the amplitude at
reference momenta. In an isotropic packet we compute with two
waves of opposite momenta.
-/

namespace X
variable (x : t.X)

theorem head : x.l.build t.c t.b x.z ∅ = t.c.m x.z :=
  Tree.build_empty ..

theorem leaf (i) : x.l.build t.c t.b x.z {i} = x.l.seed t.c t.b x.z i :=
  Tree.build_singleton ..

theorem seed (i k) (e : ∀ j, j ≠ k → x.l.input i x.z j = 0) :
    x.l.seed t.c t.b x.z i =
      (t.c.amp x.z * x.l.input i x.z k) • t.c.pols (t.b.v i) x.z k := by
  rw [Line.seed, Solo.Scene.render, SW.writeTT, Finset.sum_eq_single k, smul_smul]
  · intro j _ n; rw [e j n, zero_smul]
  · simp

variable [Solo.Theory]

theorem shell :
    Tree.Shell (t.c.m x.z) (t.b.mom t.c x.z) (x.l.seed t.c t.b x.z) Finset.univ :=
  (Solo.Theory.leading x.good).shell x.sub

variable [Tree.Theory]

theorem field : Tree.FieldOK (x.l.build t.c t.b x.z) Finset.univ :=
  x.shell.toInputs.inputFacts.field _ _

theorem amplitude (h : t.Tx) :
    Tree.action (t.b.mom t.c x.z) (x.l.build t.c t.b x.z) Finset.univ =
      Tree.amp (t.c.m x.z) (t.b.mom t.c x.z) (x.l.seed t.c t.b x.z) Finset.univ := by
  apply (x.shell.shellFacts (by rw [Finset.card_univ, h]; decide)).amplitude x.field x.head
  · intro i _
    refine ⟨0, ?_⟩
    rw [x.leaf, eq_comm, add_eq_left]
    exact Matrix.ext fun _ _ => by simp [EE.sym]
  · exact x.shell.toInputs.inputFacts.solve (D := Tree.channel Finset.univ)
      (fun _ _ s d => ⟨s.trans d.1, (Nat.add_le_add_right (Finset.card_le_card s) _).trans d.2⟩)
      x.shell.hard _

theorem calibration [FolioTheory] (h : t.Tx) (hx : x.z ∈ t.U) :
    KC.I / 2 * t.rotor x * (t.tree.guide x).lagr Finset.univ =
      kappa t.c t.b t.word x.z * pay t.word x.l x.z := by
  let r := fun i => t.c.amp x.z * x.l.input i x.z (t.word i)
  let b := Gen.basis (t.c.Γ x.z) (t.c.pol x.z) t.b.v t.word
  have e (i) : x.l.seed t.c t.b x.z i = r i • b i :=
    x.seed i (t.word i) (fun _ n => by rw [tx_input h hx, Pi.single_eq_of_ne n])
  rw [Sector.guide, replica, tree_lead, Coffer.wave_lagr, KC.I_sq, mul_neg_one, neg_neg,
    x.amplitude h, multi_smul (Tree.treeFacts ..).multi_amp r (fun i _ => e i)]
  dsimp only [r]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, h, smul_eq_mul, kappa, pay]
  have amp : t.c.ν x.z * t.c.amp x.z ^ 24 = t.c.amp x.z ^ 22 := by
    rw [Solo.Scene.ν, show 24 = 2+22 from rfl, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ x.ready.amp_ne)]
  rw [show Tree.amp (t.c.m x.z) (t.b.mom t.c x.z) b _ =
        Gen.row (t.c.Γ x.z) (t.c.G x.z) (t.c.pol x.z) t.b.v
        t.b.refHz Finset.univ t.word from rfl, ← amp, rotor]
  ring

end X

namespace X
variable {t : Test (Fin 2)} (x : t.X)
variable (hp : ∀ i, x.l.input i x.z 1 = 0)

include hp

private theorem iso_leaf (i) :
    x.l.build t.c t.b x.z {i} =
      (t.c.amp x.z * x.l.input i x.z 0) • t.c.pols (t.b.v i) x.z 0 := by
  rw [x.leaf]
  refine x.seed i 0 ?_
  intro j n
  fin_cases j
  · cases n rfl
  · exact hp _

variable [FineTheory]

private theorem polar [Solo.Theory] (i) :
    Tree.Polar (x.l.build t.c t.b x.z ∅) (t.b.mom t.c x.z i) (x.l.build t.c t.b x.z {i}) := by
  have q := (x.model.frame (t.b.v i) (t.band.refHz_low i).ne_zero).tt 0
  rw [x.head]
  constructor
  · rw [Tree.sq, Tree.dot, x.model.inv]
    exact x.model.sq (t.b.v i) _
  · rw [x.leaf]
    exact x.shell.symm i (Finset.mem_univ _)
  · rw [x.model.inv, x.iso_leaf hp, Matrix.smul_mulVec, Band.mom, q.2.1, smul_zero]
  · rw [x.model.inv, x.iso_leaf hp, EE.pair_smul, q.2.2, mul_zero]

variable {v : SW.Rosen.Vec2 KC} (hv : ∀ i, t.b.v i = v)
include hv

private theorem norm_pair :
    t.rotor x * (t.c.ν x.z *
      -EE.pair (EE.raise (t.c.m x.z)⁻¹ (x.l.build t.c t.b x.z {0}))
        (x.l.build t.c t.b x.z {1})) =
      -2 * pay 0 x.l x.z := by
  have read := (x.model.frame v one_ne_zero).read 0 0
  rw [SW.readTT, half_eq, ite_eq_left rfl, inv_mul_eq_iff_eq_mul₀ (by norm_num), mul_one] at read
  rw [x.iso_leaf hp, x.iso_leaf hp, hv, hv (1 : Fin 2), x.model.inv, EE.pair_smul,
    EE.raise_smul, EE.smul_pair, read, pay, Fin.prod_univ_two, Pi.zero_apply, Pi.zero_apply,
    rotor, Solo.Scene.ν]
  have nz := x.ready.amp_ne
  field_simp

theorem calibration_iso [Solo.Theory] [Tree.Theory] [FolioTheory] (hw : t.b.refHz 0 ^ 2 = 1) :
    t.c.m x.z * (t.rotor x • ((t.beam 0).guide x).density Finset.univ) * t.c.m x.z =
      (-2 * pay 0 x.l x.z) • Matrix.vecMulVec (t.c.mom v 1 x.z) (t.c.mom v 1 x.z) := by
  have k : ¬t.Tx := by unfold Tx; simp
  have e := x.shell.conserve
  rw [Tree.mom, Fin.sum_univ_two] at e
  have j := (x.field.fieldFacts (t.b.mom t.c x.z)).opposite
    (show (0 : Fin 2) ≠ 1 by decide) (by decide) (eq_neg_of_add_eq_zero_right e)
    (x.polar hp 0) (x.polar hp 1)
  have p : t.b.mom t.c x.z 0 = t.b.refHz 0 • t.c.mom v 1 x.z := by
    simp [Band.mom, Solo.Scene.mom, SW.Rosen.mom, hv]
  have s (u) : u ᵥ* t.c.m x.z = t.c.m x.z *ᵥ u := by
    rw [← Matrix.vecMul_transpose, x.model.symm.eq]
  rw [Sector.guide, replica, small_lead k, Coffer.wave_density, KC.I_sq, mul_neg_one, neg_neg,
    j, x.head, smul_smul (t.c.ν x.z), smul_smul, x.norm_pair hp hv, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, s, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr x.model.det), Matrix.one_mulVec,
    p, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul (t.b.refHz 0), ← pow_two,
    hw, one_smul]

end X

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress.Test
