module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.W
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ReadHull

/-!
# Finite trays

Pour the seed into a wide band, take many identical copies (tray).
Reads become the joint statistic of all the seed readings and coarse bits.
W-induction for reducing bounds back to reads.
Reynolds projection (batch) and via-pool lemma.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Maxwell

open World Sky Info CAT

/-! ## Tensor powers in Sky -/

section

open Dance

variable {S : World}
variable {X E : Type} [Finite X] [Nonempty X]

lemma multi_read (I : Type) [f : Finite I] (g : X → E) :
    multi (fun _ : I => S.read g 0 1) =
      S.read (fun x i => g (x i)) 0 1 := by
  induction I, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single I =>
    rw [← perm_inj (Equiv.piUnique _), multi_unique]
    symm
    rw [perm_eq_iff, perm_read _ _ _ zero_le_one]
    refine S.read_congr (fun x y => ?_) zero_le_one
    exact (Equiv.piUnique (fun _ : I => E)).injective.eq_iff.symm
  | split I J K e hj hk =>
    rw [← perm_inj (piSplit _ e), multi_split, hj, hk,
      ← S.read_prod _ _ zero_le_one]
    symm
    rw [perm_eq_iff, perm_read _ _ _ zero_le_one]
    refine S.read_congr (fun x y => ?_) zero_le_one
    exact (piSplit (fun _ : I => E) e).injective.eq_iff.symm

lemma preserves_multi_const (I : Type) [f : Finite I] :
    W.Preserves (fun x : S.Sky X => multi (fun _ : I => x)) := by
  refine ⟨continuous_multi.comp (continuous_pi fun _ => continuous_id), ?_⟩
  intro x hx
  induction I, f using finite_split with
  | empty =>
    convert W.isDisk_const (S.beacon _ 0) using 1
    exact Subsingleton.elim ..
  | single I =>
    convert (preserves_perm (Equiv.piUnique (fun _ : I => X)).symm).disk hx using 1
    funext z
    exact (perm_eq_iff ..).mp (multi_unique _)
  | split I J K e hj hk =>
    convert (preserves_perm (piSplit (fun _ => X) e).symm).disk (preserves_ten.disk hj hk) using 1
    funext z
    exact (perm_eq_iff ..).mp (multi_split _ _)

end

section

open Dance

variable {S : World} {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]

lemma reynolds_additive (x : S.Sky X) (e : X ≃ Y) (h : ∀ a b, e (a+b) = e a + e b) (u : ℝ) :
    (e ◂ₛ x).reynolds u = e ◂ₛ x.reynolds u :=
  x.reynolds_perm u ⟨e,h⟩

lemma reynolds_multi (I : Type) [f : Finite I] (x : S.Sky X) (u : ℝ) :
    (multi (fun _ : I => x)).reynolds u =
      multi (fun _ : I => x.reynolds u) := by
  induction I, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single I =>
    rw [← perm_inj (Equiv.piUnique _), ← reynolds_additive, multi_unique, multi_unique]
    exact fun _ _ => rfl
  | split I J K e hj hk =>
    rw [← perm_inj (piSplit _ e), ← reynolds_additive, multi_split, multi_split,
      reynolds_ten, hj, hk]
    exact fun _ _ => rfl

end

variable {S : World}

/-! ## Band extension -/

open Labels

variable {α I A : Type} [Finite α] [Finite I]
variable {R N : ℕ}

def pour (v : S.Sky (Narrow α R)) (N : ℕ) : S.Sky (Wide α N) :=
  v.expand .unit _

def join (I α : Type) (N : ℕ) : (I → Wide α N) ≃ Wide (I × α) N :=
  (Labels.pack (window (I × α) N)).toEquiv

def tray (I : Type) [Finite I] (v : S.Sky (Narrow α R)) (N : ℕ) :
    S.Sky (Wide (I × α) N) :=
  join I α N ◂ₛ multi (fun _ => pour v N)

/-- Single register at the center, after Reynolds. -/
def heart (v : S.Sky (Narrow α R)) (N : ℕ) : S.Sky (Wide α N) :=
  (pour v N).reynolds 1

/-- Many registers at the center. -/
def batch (I : Type) [Finite I] (v : S.Sky (Narrow α R)) (N : ℕ) :
    S.Sky (Wide (I × α) N) :=
  (tray I v N).reynolds 1

lemma batch_eq (v : S.Sky (Narrow α R)) (N : ℕ) :
    batch I v N = multiBand (window (I × α) N) (fun _ => heart v N) := by
  rw [batch, tray, reynolds_additive, reynolds_multi]
  · rfl
  · exact fun _ _ => rfl

omit [Finite α] in
lemma seed_le (h : R ≤ N) : SeedBand α R ≤ window α N := by
  intro i
  exact ⟨by simpa [window,SeedBand], by simp [window,SeedBand]⟩

abbrev TopBand (α : Type) (N : ℕ) : α → Band := fun _ => Band.top N

lemma pour_pack (h : R ≤ N) (v : S.Sky (Narrow α R)) :
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L)
      (e : Wide α N ≃ L × Narrow α R × Labels (TopBand α N)),
      pour v N = e.symm ◂ₛ (S.beacon L 0 ⊗ₛ (v ⊗ₛ S.beacon _ 1)) ∧
      ∀ x, (e x).2 = (fine R x, coarse x) := by
  let a : α → Band := fun _ => ⟨-N,-R,by omega⟩
  let b : α → Band := fun _ => ⟨-R,N,by omega⟩
  have g : Split (window α N) a b := fun _ => ⟨rfl,rfl,rfl⟩
  have k : Split b (SeedBand α R) (TopBand α N) := fun _ => ⟨rfl,rfl,rfl⟩
  refine ⟨Labels a,inferInstance,inferInstance,
    g.equiv.trans (.prodCongr (.refl _) k.equiv),?_,?_⟩
  · rw [pour, expand_eq _ g k, Equiv.symm_trans, perm_trans,
      Equiv.prodCongr_symm, perm_prodCongr]
    simp [stack]
  · intro x
    simp [Split.equiv_apply, extract_comp k.left, extract_comp k.right, fine, coarse]

lemma pour_read (h : R ≤ N) (f : Narrow α R → A) :
    pour (S.read f 0 1) N = S.read (stat f) 0 1 := by
  obtain ⟨L,_,_,e,p,k⟩ := pour_pack h (S.read f 0 1)
  rw [p, ← S.read_id zero_le_one, ← S.read_const () zero_le_one,
    ← S.read_prod _ _ zero_le_one, ← S.read_prod _ _ zero_le_one,
    S.perm_read _ _ zero_le_one]
  exact S.read_congr (by simp [stat,k,Prod.map]) zero_le_one

lemma tray_read (h : R ≤ N) (f : Narrow α R → A) :
    tray I (S.read f 0 1) N = S.read (stats f) 0 1 := by
  rw [tray, pour_read h, multi_read, S.perm_read _ _ zero_le_one]
  rfl

variable {v : S.Sky (Narrow α R)}

lemma pour_hull (hv : v ∈ S.readHull _) (h : R ≤ N) :
    pour v N ∈ S.readHull _ := by
  refine readHull_min (t := (fun x : S.Sky (Narrow α R) => pour x N) ⁻¹' S.readHull _) ?_ ?_ hv
  · exact (stable_readHull ..).preimage_iso
      (preserves_expand .unit (seed_le h)) (isometry_expand (seed_le h) .unit)
  · intro A f
    show pour (S.read f 0 1) N ∈ S.readHull _
    rw [pour_read h]; exact S.read_mem_hull _

lemma preserves_tray (h : R ≤ N) :
    W.Preserves (fun v : S.Sky (Narrow α R) => tray I v N) :=
  (preserves_perm _).comp ((preserves_multi_const _).comp (preserves_expand .unit (seed_le h)))

lemma tray_mix (h : R ≤ N) (x y : S.Sky (Narrow α R)) (t : ℝ) :
    tray I (mix t x y) N = mix t (tray I x N) (tray I y N) := by
  unfold tray pour
  simp only [(isometry_expand (seed_le h) .unit).catMix, ← perm_mix, mix_multi]

lemma tray_induction (hv : v ∈ S.readHull _) (h : R ≤ N)
    {U : Set (S.Sky (Wide (I × α) N))} (hs : W.Stable U)
    (hr : ∀ (A : Type) (f : Narrow α R → A), S.read (stats f) 0 1 ∈ U) :
    tray I v N ∈ U := by
  refine readHull_min (hs.preimage_mix (preserves_tray h) (fun t _ x y => tray_mix h x y t)) ?_ hv
  intro A f
  show tray I (S.read f 0 1) N ∈ U
  rw [tray_read h]; exact hr A f

lemma pour_lower (hv : v ∈ S.readHull _) (h : R ≤ N) : (pour v N).Lower 0 :=
  readHull_min (stable_lower 0) (fun _ f => read_lower f zero_le_one) (pour_hull hv h)

lemma tray_lower (hv : v ∈ S.readHull _) (h : R ≤ N) : (tray I v N).Lower 0 :=
  tray_induction hv h (stable_lower 0) (fun _ _ => read_lower _ zero_le_one)

lemma heart_caps (hv : v ∈ S.readHull _) (h : R ≤ N) : (heart v N).BoundedBy .unit :=
  (pour_lower hv h).caps_reynolds zero_le_one

lemma batch_caps (hv : v ∈ S.readHull _) (h : R ≤ N) : (batch I v N).BoundedBy .unit :=
  (tray_lower hv h).caps_reynolds zero_le_one

lemma netLen_pour (v : S.Sky (Narrow α R)) (h : R ≤ N) :
    (pour v N).netLen .unit = v.len := by
  rw [pour, netLen_expand (seed_le h)]
  simp [netLen, Span.baseLen, SeedBand]

lemma netLen_heart (v : S.Sky (Narrow α R)) (h : R ≤ N) :
    (heart v N).netLen .unit ≤ v.len := by
  rw [← netLen_pour v h]
  exact sub_le_sub (len_reynolds_le ..) le_rfl

/-! ## Reynolds spectator -/

variable {X P : Type} [Finite X] [AddCommGroup X]

def pool (P : Type) [Finite P] [Nonempty P] (x : S.Sky X) :=
  x ⊗ₛ S.beacon P 1

def stir (d : P → X) : Equiv.Perm (X × P) := shearL (-d)

omit [Finite X] in
@[simp] lemma stir_apply (d : P → X) (p) : stir d p = (p.1 + d p.2, p.2) := by
  simp [stir]

lemma via_pool (x : S.Sky X) {a b : ℝ}
    (h : ∀ (P : Type) [Finite P] [AddCommGroup P],
      ∃ U : Set (S.Sky (X × P)),
        W.Stable U ∧
        (∀ z ∈ U, a ≤ b + 2*dist (pool P (x.reynolds 1)) z) ∧
        ∀ d, stir d ◂ₛ pool P x ∈ U) :
    a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P,_,_,z,hz,hd⟩ := reynolds_approx x 1 (half_pos hε)
  obtain ⟨U,hU,hg,hf⟩ := h P
  have hz' : z ∈ U := mixHull_min hU.closed hU.mix
    (by rintro _ ⟨f,rfl⟩; simpa [pool,stir] using hf (-f)) hz
  exact (hg z hz').trans (add_le_add le_rfl (by unfold pool; linarith only [hd]))

variable [Finite P] [Nonempty P]

lemma tray_pool_induction (hv : v ∈ S.readHull _) (h : R ≤ N)
    {U : Set (S.Sky (Wide (I × α) N × P))} (hs : W.Stable U)
    (hr : ∀ (A : Type) (f : Narrow α R → A),
      S.read (Prod.map (stats f) id) 0 1 ∈ U) :
    pool P (tray I v N) ∈ U := by
  refine tray_induction hv h (U := (pool P) ⁻¹' U) (hs.preimage_iso
    (preserves_ten.preserves_left _) (isTensor.isometry_left _)) ?_
  intro A f
  simpa only [Set.mem_preimage,pool,S.read_prod _ _ zero_le_one, S.read_id zero_le_one] using hr A f

lemma tray_pool_lower (hv : v ∈ S.readHull _) (h : R ≤ N) :
    (pool P (tray I v N)).Lower 0 :=
  tray_pool_induction hv h (stable_lower 0) (fun _ _ => read_lower _ zero_le_one)

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
