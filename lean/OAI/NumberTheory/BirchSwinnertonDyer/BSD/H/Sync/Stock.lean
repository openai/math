module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold

/-!
# Finite-place stock

The concrete mixture geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open H2 Approx Row CAT
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
set_option maxHeartbeats 40000

variable {F : Type} [Field F] [NumberField F] [BSD.Places F]

instance (σ : Scale) {v : FPlace F} (z : Site v) :
    (stage σ z).geo.Geo where
  complete _ := inferInstance
  cat _ := cat0

instance (σ : Scale) {v : FPlace F} (z : Site v) :
    (stage σ z).geo.Factor where
  eq x x' y y' := by rw [cross,Stage.dist_ten_sq]; ring

structure Stock (F : Type) [Field F] [NumberField F] [BSD.Places F] where
  σ : Scale
  s : Finset (FPlace F)
  hs : s.Nonempty

namespace Stock

variable (D : Stock F) {A B C : G F}

abbrev Spot := ↥D.s

instance : Nonempty D.Spot := D.hs.to_subtype

abbrev Rules := ∀ v : D.Spot, Ash (Sample v.val)

abbrev I := ℕ × D.Rules

abbrev Ω := (v : D.Spot) × Sample v.val

def quadrature : Ultrafilter D.Rules :=
  (Ash.approx_ultra (fun v : D.Spot => sampleMean v.val)).choose

def u : Ultrafilter D.I := D.σ.u.bind fun n => D.quadrature.map (Prod.mk n)

lemma fst_lim : Tendsto (fun i : D.I => i.1) D.u D.σ.f := fun s h => by
  show ∀ᶠ n in D.σ.f, ∀ᶠ _ in D.quadrature.toFilter, n ∈ s
  filter_upwards [h] with n hn using .of_forall fun _ => hn


lemma rule_close (v : D.Spot) (f : ℕ → Sample v.val → ℝ)
    (h : ∀ᶠ n in D.σ.f, Dom (f n)) :
    Tendsto (fun i : D.I => sampleMean v.val (f i.1) - i.2 v (f i.1)) D.u (𝓝 0) := by
  intro s hs
  show ∀ᶠ n in D.σ.f, ∀ᶠ r in D.quadrature.toFilter, sampleMean v.val (f n) - r v (f n) ∈ s
  filter_upwards [h] with n hn
  have l := (Ash.approx_ultra (fun v : D.Spot => sampleMean v.val)).choose_spec v hn
  exact (l.const_sub _).eventually (eventually_mem_set.mpr (by simpa using hs))

@[instance_reducible]
def pot : Bowl (G F) where
  I := D.I
  Ω := D.Ω
  u := D.u
  X i w := (stage D.σ (Site.mk i.1 w.2)).geo

def water := ∑ v ∈ D.s, wf v

lemma water_pos : 0 < D.water := Finset.sum_pos (fun _ _ => wf_pos _) D.hs

lemma sum_wf : ∑ v : D.Spot, wf v.val = D.water :=
  Finset.sum_attach ..

def portion (v : D.Spot) := wf v.val / D.water

lemma portion_pos (v) : 0 < D.portion v := div_pos (wf_pos _) D.water_pos

lemma portion_sum : ∑ v, D.portion v = 1 := by
  unfold portion
  rw [← Finset.sum_div, D.sum_wf, div_self D.water_pos.ne']

def drop (v : D.Spot) : D.pot.Ink :=
  fun i => (i.2 v).map (fun r => (⟨v,r⟩ : D.Ω))

def broth : D.pot.Ink :=
  fun i => Ash.blend (fun v => D.drop v i) D.portion D.portion_pos D.portion_sum


lemma broth_eq (i) (f) : D.water * D.broth i f =
    ∑ v : D.Spot, wf v.val * D.drop v i f := by
  rw [broth,Ash.blend_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [← mul_assoc,portion,mul_div_cancel₀ _ D.water_pos.ne']

lemma drop_support {v : D.Spot} {i} {w} (h : w ∈ (D.drop v i).support) :
    ∃ r, (⟨v,r⟩ : D.Ω) = w := Ash.map_support _ _ h

abbrev soup := D.pot.mixSpace D.broth

abbrev Color := D.pot.Shade D.broth

@[instance_reducible]
def spot (v : D.Spot) : D.Color where
  ink := D.drop v
  sub := ⟨_,fun i => Ash.blend_under (fun v => D.drop v i) _ D.portion_pos D.portion_sum v⟩

/-- A point at each site. -/
abbrev Note (A : G F) := ∀ v : D.Spot, ∀ z : Site v.val, (stage D.σ z).geo.pt A

variable {D} {m : D.pot.Ink}

def tune (x : D.Note A) : D.pot.Choir A :=
  fun i w => x w.1 ⟨i.1, w.2⟩

def Safe (x : D.Note A) :=
  ∃ c : ℝ, ∀ᶠ n in D.σ.f, ∀ v r, dist (x v ⟨n,r⟩) 0 ≤ c

def Has (a : (D.pot.mixSpace m).pt A) (x : D.Note A) := Bowl.Sung a (tune x)


def cook (D : Stock F) (m) (x : D.Note A) := D.pot.blend m (tune x)

variable {x x' : D.Note A} {y : D.Note B}
  {a a' : (D.pot.mixSpace m).pt A} {b : (D.pot.mixSpace m).pt B}

lemma Safe.has (h : Safe x) (m) : Has (D.cook m x) x := by
  obtain ⟨c,h⟩ := h
  apply Bowl.sung_of_bound (c := c^2)
  filter_upwards [D.fst_lim.eventually h] with i hi
  refine Ash.le _ fun w => ?_
  rw [dist_comm]
  exact pow_le_pow_left₀ dist_nonneg (hi _ _) _

lemma has_zero : Has (0 : (D.pot.mixSpace m).pt A) (fun _ _ => 0) := Bowl.sung_zero

lemma Has.color {a : D.soup.pt A} (h : Has a x) (s : D.Color) :
    Has (s.project.map a) x := Bowl.Sung.project h s

namespace Has

variable (h : Has a x)
include h

lemma sung : Bowl.Sung a (tune x) := h

lemma unique (k : Has a' x) : a = a' := h.sung.unique k

lemma eq_of_ae (k : Has a' x')
    (e : ∀ᶠ n in D.σ.f, ∀ v r, x v ⟨n,r⟩ = x' v ⟨n,r⟩) : a = a' :=
  h.sung.eq_of_ae k.sung ((D.fst_lim.eventually e).mono fun _ g _ _ => g _ _)

lemma le (k : Has a' x')
    (e : ∀ᶠ n in D.σ.f, ∀ v r, x v ⟨n,r⟩ ≤ x' v ⟨n,r⟩) : a ≤ a' :=
  h.sung.le k.sung ((D.fst_lim.eventually e).mono fun _ g _ _ => g _ _)


lemma dist_eq (k : Has a' x') {d : ℝ}
    (e : ∀ᶠ n in D.σ.f, ∀ v r, dist (x v ⟨n,r⟩) (x' v ⟨n,r⟩) = d) :
    dist a a' = d := by
  have hd : 0 ≤ d := by
    obtain ⟨_,g⟩ := e.exists
    rw [← g (Classical.arbitrary _) (Classical.arbitrary _)]
    exact dist_nonneg
  apply (sq_eq_sq₀ dist_nonneg hd).mp
  refine tendsto_nhds_unique_of_eventuallyEq (h.sung.dist_lim k.sung) tendsto_const_nhds ?_
  filter_upwards [D.fst_lim.eventually e] with i hi
  simp [tune,show ∀ v r, _ from fun v r => hi v r]

lemma dist_le (k : Has a' x') {d : ℝ} (hd : 0 ≤ d)
    (e : ∀ᶠ n in D.σ.f, ∀ v r, dist (x v ⟨n,r⟩) (x' v ⟨n,r⟩) ≤ d) :
    dist a a' ≤ d := by
  refine le_of_sq_le_sq (le_of_tendsto (h.sung.dist_lim k.sung) ?_) hd
  filter_upwards [D.fst_lim.eventually e] with i hi
  exact Ash.le _ fun _ => pow_le_pow_left₀ dist_nonneg (hi _ _) _

lemma vol_eq {d : ℝ}
    (e : ∀ᶠ n in D.σ.f, ∀ v r, vol (x v ⟨n,r⟩) = d) : vol a = d := by
  refine tendsto_nhds_unique_of_eventuallyEq h.sung.vol_lim tendsto_const_nhds ?_
  filter_upwards [D.fst_lim.eventually e] with i hi
  simp [tune,show ∀ v r, _ from fun v r => hi v r]


lemma act (e : A ≅ B) : Has (e ◃ a) (fun v z => e ◃ x v z) := h.sung.act e

lemma ten (k : Has b y) : Has (a ⊗ₛ b) (fun v z => x v z ⊗ₛ y v z) := h.sung.ten k.sung

lemma blk (k : Has b y) (s : SumFrame A B C) :
    Has s⟬a,b⟭ (fun v z => s⟬x v z,y v z⟭) := h.sung.blk k.sung s

lemma sup (k : Has a' x') : Has (a ⊔ a') (fun v z => x v z ⊔ x' v z) := h.sung.sup k.sung

lemma inf (k : Has a' x') : Has (a ⊓ a') (fun v z => x v z ⊓ x' v z) := h.sung.inf k.sung

lemma shift (t) : Has (shift t a) (fun v z => shift t (x v z)) := h.sung.shift t

lemma mix (k : Has a' x') (t) : Has (mix t a a') (fun v z => mix t (x v z) (x' v z)) :=
  h.sung.mix k.sung t

lemma crop (k : Has a' x') (t) :
    Has (crop a t a') (fun v z => crop (x v z) t (x' v z)) := h.sung.crop k.sung t

end Has


abbrev Path (D : Stock F) (A : G F) := Trail D.σ D.s A

/-- Evaluate a trail. Explicit D helps inference. -/
def stop (D : Stock F) (x : D.Path A) (t : ℝ) : D.Note A := fun v z => x v z t

def route (D : Stock F) (m) (x : D.Path A) (t : ℝ) := D.cook m (D.stop x t)

/-- Sufficient control for obtaining a ray in the mixed cone. -/
structure Stem (D : Stock F) (x : D.Path A) : Prop where
  one : Safe (D.stop x 1)
  rays : ∀ᶠ n in D.σ.f, ∀ v r, x v ⟨n,r⟩ 0 = 0 ∧
    Ray (x v ⟨n,r⟩) (dist (x v ⟨n,r⟩ 1) 0)
  tight (t) : 0 ≤ t → ∀ ε > 0, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in D.σ.f, ∀ v r,
    dist (crop 0 c (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t) ≤ ε

namespace Stem
variable {x : D.Path A} (h : D.Stem x)
include h

lemma safe {t} (ht : 0 ≤ t) : Safe (D.stop x t) := by
  obtain ⟨c,hc⟩ := h.one
  refine ⟨t*c,?_⟩
  filter_upwards [h.rays,hc] with n g hn v r
  change dist (x v ⟨n,r⟩ t) 0 ≤ _
  obtain ⟨e,k⟩ := g v r
  have := k.dist_zero ht
  rw [e] at this
  rw [dist_comm,this]
  exact mul_le_mul_of_nonneg_left (hn v r) ht


lemma has (m) {t} (ht : 0 ≤ t) : Has (D.route m x t) (D.stop x t) :=
  (h.safe ht).has m

lemma zero (m) : D.route m x 0 = 0 :=
  (h.has m le_rfl).eq_of_ae has_zero (h.rays.mono fun _ g v r => (g v r).1)

lemma ray (m) : Ray (D.route m x) (dist (D.route m x 1) 0) := by
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.has m hs).sung.dist_lim (h.has m ht).sung)
    (((h.has m zero_le_one).sung.dist_lim has_zero.sung).const_mul _) ?_
  filter_upwards [D.fst_lim.eventually h.rays] with i g
  rw [← Ash.cmul]
  refine congrArg _ (funext fun w => ?_)
  simp only [tune,stop]
  rw [(g _ _).2 hs ht,mul_pow]

lemma near (m) {t} (ht : 0 ≤ t) : Near 0 (D.route m x t) := by
  rw [Near,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c,hc,g⟩ := h.tight t ht (ε/2) (half_pos hε)
  refine ⟨_,bound_crop 0 (D.route m x t) c,?_⟩
  rw [dist_comm]
  exact ((has_zero.crop (h.has m ht) c).dist_le (h.has m ht) (half_pos hε).le g).trans_lt (half_lt_self hε)

end Stem
end Stock

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
