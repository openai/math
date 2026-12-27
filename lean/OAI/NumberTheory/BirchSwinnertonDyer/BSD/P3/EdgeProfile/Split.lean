module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regular

/-!
# Clopen splitting

The punctured ring splits into a product along a clopen decomposition
of the profile. We provide local-detection and extension APIs for all
three rings.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
open TopologicalSpace Set Common.Hodge

variable {p : Nat.Primes} (h k : EdgeProfile p)

/-- Cover induction on a profile by binary splitting. -/
lemma local_induction (P : (k : EdgeProfile p) → k ≤ h → Prop)
    (zero : P 0 (zero_le h))
    (split : ∀ k (le : k ≤ h) (U : Clopens (WeilGroup p)),
      P (k.restrict U) ((k.restrict_le U).trans le) →
      P (k.restrict Uᶜ) ((k.restrict_le Uᶜ).trans le) → P k le)
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      ∀ k le, k.support ⊆ (U : Set _) → P k le) : P h le_rfl := by
  classical
  choose U m good using fun g : h.support ↦ loc _ g.2
  obtain ⟨s, cov⟩ := h.compact.elim_finite_subcover (fun g ↦ (U g : Set _))
    (fun g ↦ (U g).isClopen.isOpen) (fun g mg ↦ by apply mem_iUnion.mpr; exact ⟨⟨g,mg⟩,m _⟩)
  suffices ∀ k le, k.support ⊆ ⋃ g ∈ s, (U g : Set _) → P k le from this _ _ cov
  clear cov
  induction s using Finset.induction_on with
  | empty =>
    intro k le cov
    have : k = 0 := ext fun g ↦ k.notMem_support.mp fun mg ↦ by simpa using cov mg
    subst k; exact zero
  | insert g s _ ih =>
    intro k le cov
    apply split k le (U g)
    · exact good g _ _ (by rw [support_restrict]; exact inter_subset_left)
    · apply ih
      rw [support_restrict]
      rintro a ⟨ma,mas⟩
      rw [Finset.set_biUnion_insert] at cov
      exact (cov mas).resolve_left ma

variable (U : Clopens (WeilGroup p))

lemma split_inj (a b : h.R)
    (pos : h.res _ (h.restrict_le U) a = h.res _ (h.restrict_le U) b)
    (neg : h.res _ (h.restrict_le Uᶜ) a = h.res _ (h.restrict_le Uᶜ) b) : a = b :=
  sub_eq_zero.mp (h.split_ker U _ (by simp [pos]) (by simp [neg]))

lemma eq_of_local {a b : h.R}
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      h.res _ (h.restrict_le U) a = h.res _ (h.restrict_le U) b) : a = b := by
  rw [← h.res_self a, ← h.res_self b]
  apply h.local_induction (fun k le ↦ h.res k le a = h.res k le b) (Subsingleton.elim ..)
  · intro k le V p n; exact k.split_inj V _ _ (by simpa) (by simpa)
  intro g mg
  obtain ⟨V,m,e⟩ := loc g mg
  exact ⟨V,m,fun k le s ↦ by
    simpa using congrArg ((h.restrict V).res k (le_restrict.mpr ⟨le,s⟩)) e⟩

lemma splitP_inj (a b : h.Punct)
    (pos : h.resP _ (h.restrict_le U) a = h.resP _ (h.restrict_le U) b)
    (neg : h.resP _ (h.restrict_le Uᶜ) a = h.resP _ (h.restrict_le Uᶜ) b) : a = b := by
  obtain ⟨n,c,e⟩ := h.punct_clear (a-b)
  have : c = 0 := by
    apply h.split_inj U
    · apply toPunct_injective
      rw [← resP_toPunct, ← e, map_mul, map_sub, pos]; simp
    · apply toPunct_injective
      rw [← resP_toPunct, ← e, map_mul, map_sub, neg]; simp
  rw [this,map_zero] at e
  exact sub_eq_zero.mp ((h.isUnit_X.pow n).mul_right_eq_zero.mp e)

lemma splitP_extend (a : (h.restrict U).Punct) :
    ∃ b, h.resP _ (h.restrict_le U) b = a ∧ h.resP _ (h.restrict_le Uᶜ) b = 0 := by
  obtain ⟨m,c,e⟩ := (h.restrict U).punct_clear a
  obtain ⟨n,hn⟩ := h.canExtend_pow U
  obtain ⟨d,pos,neg⟩ := hn c
  obtain ⟨b,eb⟩ := (h.isUnit_X.pow (n+m)).dvd (a := h.toPunct d)
  refine ⟨b, ((h.restrict U).isUnit_X.pow (n+m)).mul_left_cancel ?_,
    ((h.restrict Uᶜ).isUnit_X.pow (n+m)).mul_left_cancel ?_⟩
  · have eq := congrArg (h.resP _ (h.restrict_le U)) eb.symm
    simpa [pos, pow_add, mul_assoc, e] using eq
  · simpa [neg] using congrArg (h.resP _ (h.restrict_le Uᶜ)) eb.symm

lemma splitP_surj (a : (h.restrict U).Punct) (b : (h.restrict Uᶜ).Punct) :
    ∃ c, h.resP _ (h.restrict_le U) c = a ∧ h.resP _ (h.restrict_le Uᶜ) c = b := by
  obtain ⟨a',ea,ea'⟩ := h.splitP_extend U a
  obtain ⟨b',eb,eb'⟩ := h.splitP_extend Uᶜ b
  have eb'' : h.resP _ (h.restrict_le U) b' = 0 := by rw [← compl_compl U]; exact eb'
  exact ⟨a'+b',by simp [ea,eb''],by simp [eb,ea']⟩

lemma splitP_dvd {a b : h.Punct}
    (pos : h.resP _ (h.restrict_le U) a ∣ h.resP _ (h.restrict_le U) b)
    (neg : h.resP _ (h.restrict_le Uᶜ) a ∣ h.resP _ (h.restrict_le Uᶜ) b) : a ∣ b := by
  obtain ⟨c,ec⟩ := pos
  obtain ⟨d,ed⟩ := neg
  obtain ⟨e,he,he'⟩ := h.splitP_surj U c d
  exact ⟨e,h.splitP_inj U _ _ (by rw [map_mul, he, ec]) (by rw [map_mul, he', ed])⟩

instance : Subsingleton (0 : EdgeProfile p).Punct :=
  (0 : EdgeProfile p).toPunct.codomain_trivial

instance : Subsingleton (0 : EdgeProfile p).Laurent :=
  (0 : EdgeProfile p).toLaurent.codomain_trivial

lemma eqP_of_local {a b : h.Punct}
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      h.resP _ (h.restrict_le U) a = h.resP _ (h.restrict_le U) b) : a = b := by
  rw [← h.resP_self a, ← h.resP_self b]
  apply h.local_induction (fun k le ↦ h.resP k le a = h.resP k le b) (Subsingleton.elim ..)
  · intro k le V p n; exact k.splitP_inj V _ _ (by simpa) (by simpa)
  intro g mg
  obtain ⟨V,m,e⟩ := loc g mg
  exact ⟨V,m,fun k le s ↦ by
    simpa using congrArg ((h.restrict V).resP k (le_restrict.mpr ⟨le,s⟩)) e⟩

lemma dvdP_of_local {a b : h.Punct}
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      h.resP _ (h.restrict_le U) a ∣ h.resP _ (h.restrict_le U) b) : a ∣ b := by
  rw [← h.resP_self a, ← h.resP_self b]
  apply h.local_induction (fun k le ↦ h.resP k le a ∣ h.resP k le b) ⟨0,Subsingleton.elim ..⟩
  · intro k le V p n; exact k.splitP_dvd V (by simpa) (by simpa)
  intro g mg
  obtain ⟨V,m,e⟩ := loc g mg
  exact ⟨V,m,fun k le s ↦ by
    simpa using map_dvd ((h.restrict V).resP k (le_restrict.mpr ⟨le,s⟩)) e⟩

lemma pow_dvdL_of_local (n : ℕ) (a : h.Laurent)
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      (p : (h.restrict U).Laurent)^n ∣ h.resL _ (h.restrict_le U) a) :
    (p : h.Laurent)^n ∣ a := by
  obtain ⟨b,hb⟩ := PComp.approx p a n
  suffices (p : h.Punct)^n ∣ b by simpa using dvd_add hb ((PComp.pow_dvd_of_iff p n b).mpr this)
  refine h.dvdP_of_local fun g mg ↦ ?_
  obtain ⟨V,m,e⟩ := loc g mg
  use V,m
  have H := map_dvd (h.resL _ (h.restrict_le V)) hb
  rw [map_pow, map_natCast, map_sub, resL_of] at H
  rw [map_pow, map_natCast, ← PComp.pow_dvd_of_iff p]
  simpa using dvd_sub e H

lemma eqL_of_local {a b : h.Laurent}
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      h.resL _ (h.restrict_le U) a = h.resL _ (h.restrict_le U) b) : a = b := by
  refine sub_eq_zero.mp (pHaus p fun n ↦ h.pow_dvdL_of_local n _ fun g mg ↦ ?_)
  obtain ⟨V,m,e⟩ := loc g mg
  exact ⟨V,m,by simp [e]⟩

lemma splitL_inj (a b : h.Laurent)
    (pos : h.resL _ (h.restrict_le U) a = h.resL _ (h.restrict_le U) b)
    (neg : h.resL _ (h.restrict_le Uᶜ) a = h.resL _ (h.restrict_le Uᶜ) b) : a = b :=
  h.eqL_of_local fun g _ ↦ by by_cases m : g ∈ U; exact ⟨U,m,pos⟩; exact ⟨Uᶜ,m,neg⟩

lemma punct_of_local (a : h.Laurent)
    (loc : ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
      h.resL _ (h.restrict_le U) a ∈ range (PComp.of p)) :
    a ∈ range (PComp.of p) := by
  rw [← h.resL_self a]
  apply h.local_induction (fun k le ↦ h.resL k le a ∈ range (PComp.of p)) ⟨0,Subsingleton.elim ..⟩
  · rintro k le V ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,hz,hz'⟩ := k.splitP_surj V x y
    exact ⟨z,k.splitL_inj V _ _ (by simp [hz,hx]) (by simp [hz',hy])⟩
  intro g mg
  obtain ⟨V,m,x,e⟩ := loc g mg
  exact ⟨V,m,fun k le s ↦ ⟨(h.restrict V).resP k (le_restrict.mpr ⟨le,s⟩) x, by
    rw [← resL_of, e, resL_resL]⟩⟩

variable {ι : Type*} (s : Finset ι) (V : ι → Clopens (WeilGroup p))

lemma extend_cover
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ g ∈ h.support, g ∈ V i → g ∉ V j)
    (w : h.R) (ext : ∀ i ∈ s, h.CanExtend (V i) w)
    (a : ∀ i ∈ s, (h.restrict (V i)).R) :
    ∃ b : h.R, ∀ i (m : i ∈ s), h.res _ (h.restrict_le (V i)) b =
      h.res _ (h.restrict_le (V i)) w * a i m := by
  choose! b pos neg using fun i mi ↦ ext i mi (a i mi)
  refine ⟨∑ i ∈ s, b i, fun i mi ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem i mi _]
  · exact pos i mi
  intro j mj ne
  have le : h.restrict (V i) ≤ h.restrict (V j)ᶜ := by
    rw [le_restrict, support_restrict]
    exact ⟨h.restrict_le _,fun g m ↦ disj i mi j mj ne.symm g m.2 m.1⟩
  simpa using congrArg ((h.restrict (V j)ᶜ).res _ le) (neg j mj)

lemma integralL_cover
    (cov : ∀ g ∈ h.support, ∃ i ∈ s, g ∈ V i)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∀ g ∈ h.support, g ∈ V i → g ∉ V j)
    (w : h.R) (ext : ∀ i ∈ s, h.CanExtend (V i) w)
    (a : h.Laurent) (loc : ∀ i ∈ s,
      h.resL _ (h.restrict_le (V i)) a ∈ range (h.restrict (V i)).toLaurent) :
    h.toLaurent w * a ∈ range h.toLaurent := by
  choose b hb using loc
  obtain ⟨c,hc⟩ := h.extend_cover s V disj w ext b
  refine ⟨c,h.eqL_of_local fun g mg ↦ ?_⟩
  obtain ⟨i,mi,m⟩ := cov g mg
  exact ⟨V i,m,by rw [map_mul,resL_toLaurent,resL_toLaurent,hc i mi,map_mul,hb]⟩

lemma poleBound_degree (D : ℝ) (hn : 0 ≤ D) (a : h.Laurent)
    (loc : ∀ d ∈ h.degrees,
      (h.piece d).HasPoleBound D (h.resL _ (h.piece_le d) a)) :
    h.HasPoleBound (h.mass + D) a := by
  intro s hs
  obtain ⟨t,u,ht,hu,rfl⟩ := nnrat_split h.mass_nonneg hn hs
  rw [AInf.zPow_add,map_mul,map_mul,mul_assoc]
  apply h.integralL_cover h.degrees (fiber p)
  · exact fun g m ↦ ⟨_, h.mem_degrees.mpr ⟨g,m,rfl⟩, rfl⟩
  · intro i _ j _ ne g _ hi hj
    exact ne ((mem_fiber.mp hi).symm.trans (mem_fiber.mp hj))
  · intro i _
    exact h.canExtend_degree i t ht
  · intro i mi
    rw [map_mul,resL_toLaurent,res_x]
    exact loc i mi u hu

variable {h U} in
lemma CanExtend.mul {w : h.R} (cw : h.CanExtend U w) (a : h.R) :
    h.CanExtend U (w*a) := by
  intro x
  obtain ⟨b,hb,hb'⟩ := cw (h.res _ (h.restrict_le U) a * x)
  exact ⟨b, by rw [hb,map_mul,mul_assoc], hb'⟩

lemma canExtend_many : ∃ n : ℕ, ∀ i ∈ s, h.CanExtend (V i) (h.X^n) := by
  choose n hn using fun i ↦ h.canExtend_pow (V i)
  refine ⟨s.sup n, fun i mi ↦ ?_⟩
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) mi)
  rw [e,pow_add]
  exact (hn i).mul _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
