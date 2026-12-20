module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Depth
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FinitePt
import Mathlib.RingTheory.LocalRing.Quotient

/-! # Local indices of deep subgroups -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {S : Scheme.{0}} {G : AGp S} {k : Type} [Field k] [Finite k]
    {s : S.pt (O k)} {l : ℕ}

lemma finite_cut :
    Finite ((O k) ⧸ ideal (u k ^ l)) := by
  have : Finite (IsLocalRing.ResidueField (O k)) :=
    Finite.of_injective _ PowerSeries.residueFieldOfPowerSeries.injective
  exact IsLocalRing.finite_quotient_iff.mpr ⟨l, by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow]⟩

omit [Finite k] in
lemma local_cut (hl : 0 < l) :
    IsLocalRing ((O k) ⧸ ideal (u k ^ l)) := by
  have := Ideal.Quotient.nontrivial_iff.mpr (show ideal (u k ^ l) ≠ ⊤ from
    mt Ideal.span_singleton_eq_top.mp (pow_small k hl))
  have := (cut_surj (u k ^ l)).isLocalHom
  exact IsLocalRing.of_surjective _ (cut_surj _)

lemma level_finite (hl : 0 < l) : (level G s l).index ≠ 0 := by
  have := local_cut (k := k) hl
  have := finite_cut (k := k) (l := l)
  have := G.finite_pt (s.map (cut (u k ^ l)))
  rw [level,U, AddSubgroup.index_ker]
  exact Nat.card_pos.ne'

abbrev mulLevel (l : ℕ) : AddSubgroup (G.Tan s) :=
  (G.tanMap (cut (u k ^ l)) rfl).toAddMonoidHom.ker

def Cost (v : ℚ) (H : AddSubgroup (G.pt s)) (K : AddSubgroup (G.Tan s)) : Prop :=
  (H.index : ℚ) = v * K.index

variable [S.IsSeparated] [Smooth G.alg.π]

omit [Finite k] [S.IsSeparated] in
lemma mem_mulLevel (t : G.Tan s) : t ∈ mulLevel l ↔ ∃ t', t = u k ^ l • t' :=
  tan_cut_eq_zero ..

omit [Finite k] in
lemma Cost.step {v} (hl : 0 < l)
    (c : Cost v (level G s l) (mulLevel l))
    {H : AddSubgroup (G.pt s)} {K : AddSubgroup (G.Tan s)}
    (a : H ≤ level G s l) (b : K ≤ mulLevel l)
    (h : ∀ x t, Matches (u k ^ l) x t → (x ∈ H ↔ u k ^ l • t ∈ K)) :
    Cost v H K := by
  let P : AddSubgroup (G.pt s × G.Tan s) :=
    { carrier := {z | Matches (u k ^ l) z.1 z.2}
      zero_mem' := Matches.zero _
      add_mem' := fun a b => Matches.add a b
      neg_mem' := Matches.neg }
  let f : P →+ level G s l :=
    { toFun := fun z => ⟨z.1.1, Matches.mem z.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let g : P →+ mulLevel (G := G) (s := s) l :=
    { toFun := fun z => ⟨u k ^ l • z.1.2,(mem_mulLevel _).mpr ⟨_,rfl⟩⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun _ _ => Subtype.ext (smul_add ..) }
  have hf : Surjective f := fun ⟨x,hx⟩ => by
    obtain ⟨t,m⟩ := level_exists hl hx
    exact ⟨⟨(x,t),m⟩,rfl⟩
  have hg : Surjective g := fun ⟨t,ht⟩ => by
    obtain ⟨t,rfl⟩ := (mem_mulLevel _).mp ht
    obtain ⟨x,m⟩ := level_realize hl t
    exact ⟨⟨(x,t),m⟩,rfl⟩
  have e : H.relIndex (level G s l) = K.relIndex (mulLevel l) := by
    rw [AddSubgroup.relIndex,AddSubgroup.relIndex,
      ← AddSubgroup.index_comap_of_surjective _ hf,
      ← AddSubgroup.index_comap_of_surjective _ hg]
    exact congrArg _ (AddSubgroup.ext fun z => h _ _ z.2)
  rw [Cost, ← AddSubgroup.relIndex_mul_index a, ← AddSubgroup.relIndex_mul_index b,
    Nat.cast_mul,Nat.cast_mul,e,c]
  ac_rfl

omit [Finite k] in
lemma Cost.levels {v} (c : Cost v (level G s 1) (mulLevel 1)) (hl : 1 ≤ l) :
    Cost v (level G s l) (mulLevel l) := by
  induction l, hl using Nat.le_induction with
  | base => exact c
  | succ n hn ih =>
    refine ih.step hn (level_dec (by omega)) (fun t ht => ?_) (fun x t m => ?_)
    · rw [mem_mulLevel] at ht ⊢
      obtain ⟨_,rfl⟩ := ht
      rw [pow_add,mul_smul]
      exact ⟨_,rfl⟩
    · rw [m.level_add hn,mem_mulLevel,pow_add]
      simp only [mul_smul, (smul_right_injective (G.Tan s) (pow_ne_zero n (u_reg k))).eq_iff]

lemma Cost.cell {I : Type} {g : Grid G I k} {c j} (gap : g.Gap c) (hj : 3*c < j)
    {v} (cost : Cost v (level G g.s 1) (mulLevel 1)) :
    Cost v (g.cell c j) (g.lattice j).toAddSubgroup ∧ (g.cell c j).index ≠ 0 := by
  refine ⟨(cost.levels (by omega : 1 ≤ j-c)).step (by omega)
    Grid.cell_le_level ?_ ?_, ne_zero_of_dvd_ne_zero (level_finite (by omega : 0 < j+c))
      (AddSubgroup.index_dvd_of_le (gap.level_le_cell hj))⟩
  · intro t ht
    obtain ⟨_,_,h⟩ := (gap.lattice_cancel le_rfl (n := j-c)).mp (by
      rwa [Nat.sub_add_cancel (by omega : c ≤ j)])
    exact (mem_mulLevel t).mpr ⟨_,h⟩
  · intro x t m
    rw [gap.mem_iff hj m]
    simpa only [Submodule.mem_toAddSubgroup,Nat.sub_add_cancel (by omega : c ≤ j)] using
      (Grid.smul_mem_lattice (g := g) (j := c) (t := t) (n := j-c)).symm

omit [Finite k] [S.IsSeparated] in
lemma cost_base {k' : Type} [Field k'] [Finite k'] (f : O k →+* k')
    (hf : Surjective f) {t : S.pt k'} (e : s.map f = t) :
    Cost ((Nat.card (G.pt t) : ℚ) / Nat.card (G.Lie t))
      (level G s 1) (mulLevel 1) := by
  have ker : RingHom.ker f = ideal (u k ^ 1) := by
    rw [IsLocalRing.ker_eq_maximalIdeal _ hf,PowerSeries.maximalIdeal_eq_span_X,pow_one]

  let j := Ideal.Quotient.lift _ f (show ∀ x ∈ ideal (u k ^ 1), f x = 0 from
    fun _ hx => ker.ge hx)
  have hj : Injective j := (injective_iff_map_eq_zero j).mpr fun x hx => by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ker.le hx)
  have ej : (s.map (cut (u k ^ 1))).map j = t := (Scheme.pt.map_map ..).trans e
  have k₁ : level G s 1 = (G.map f e).ker := by
    ext
    rw [level,mem_U, ← map_eq_zero_iff _ (agp_injective hj G ej), AGp.map_map]
    rfl
  have k₂ : mulLevel 1 = (G.tanMap f e).toAddMonoidHom.ker := by
    ext
    change G.tanMap (cut (u k ^ 1)) rfl _ = 0 ↔ _
    rw [← map_eq_zero_iff _ (tan_injective j hj ej), AGp.tanMap_tanMap]
    rfl
  have : IsAdicComplete (RingHom.ker f) (O k) := by rw [ker,pow_one]; exact u_adic
  have : Finite (G.Tan t) := Module.finite_of_finite k'
  rw [Cost,k₁,k₂,AddSubgroup.index,AddSubgroup.index,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (agp_lift f hf G e)).toEquiv,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (G.tanMap f e).toAddMonoidHom ((G.isBC_tanMap f e).surjective hf)).toEquiv,
    Nat.card_congr (G.lieTan t).toEquiv,div_mul_cancel₀]
  exact_mod_cast Nat.card_pos.ne'

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
