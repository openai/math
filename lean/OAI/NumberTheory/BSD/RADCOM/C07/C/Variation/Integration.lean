module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Test
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Expand
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Base
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Induct
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows

/-!
# Variation theorem from test-extension and Gram rules
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open Sheet Eul

def ray (i : ℕ) (e : Edge) : LinkRay := ⟨i,e.a,e.b,1,0⟩

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB]

/-- The necessary consequences of the quaternionic test theory. -/
structure Input (ℓ : C.LocLen) (Y : Tests T C) : Prop where
  real (F : Pen T C) : F.Sound (fun X => ℓ.Local X.full) →
    ∀ d ∈ F.dom, ∀ v : QRow ℕ, v.Cols F.supp → v.Ray .E →
      (F.gram Y ℓ.obj d).quad v.adj =
        ℓ.obj (F.obj (d + v.sq)) - ℓ.obj (F.obj d)
  expansion {S D} {e : Edge} :
    Disjoint S e.supp → color e.a = .E → color e.b = .E →
    Expansion ℓ S D (Y {e})
  link (F : Pen T C) (h : F.Sound (fun X => ℓ.Local X.full))
      (k : Fin 4) (e : Edge) (hd : Disjoint F.supp e.supp)
      (ha : color e.a = .E) (hb : color e.b = .E) (hq : e.q = qb k)
      (d) (hpos : d ∈ F.dom) (i) (hi : i ∈ F.supp) (hc : color i = .E)
      (v : QRow ℕ) (hv : v.Cols F.supp) :
    ∃ c : ℝ, ∀ t : ℚ,
      ((F.prod (Y {e})).gram Y ℓ.obj ((ray i e).point d t)).quad (peel i k e.b v).adj =
        c + t * (F.gram Y ℓ.obj d).quad v.adj

variable {ℓ : C.LocLen} {Y : Tests T C} {J : PSys}
  (hy : Y.Tuned J (fun X => ℓ.Local X.full) ℓ.obj)
include hy

universe u v
variable {I : Type u} {E : Type v} {N : Net T C I E} {σ}
  (hn : N.Valid ℓ σ) {i : ℕ} (hi : i ∈ N.S) {e : Edge} (ha : color e.a = .E)
  (hx : Expansion ℓ N.S N.D (Y {e}))

private theorem mkPair {F : Pen T C} (hn : N.Valid ℓ σ) (hi : i ∈ N.S)
    (ha : color e.a = .E) (hx : Expansion ℓ N.S N.D (Y {e}))
    (hf : Good ℓ N.S N.D F) :
    (ray i e).Pair F (F.prod (Y {e})) ℓ :=
  LinkRay.pair_of_joint hy hf.toSound (hx.sound hf) (hx.joint hf) (by rw [hf.supp]; exact hi)
    rfl rfl ((hn.color hi).trans ha.symm)

variable [C.Ab]

private theorem scale_arr (f : C.Arr) (hf : ℓ.Local f.src.full)
    {s} (hs : Batch s) {d} (hd : d ∈ (Y s).dom) :
    ℓ.arr (f * ((Y s).obj d).id) = ℓ.arr f * J s d := by
  obtain ⟨p,m,hm,hp,hm',rfl⟩ := f.exists_epi_mono_fact
  have hl : ℓ.Local m.src.full := hm ▸ ℓ.local_of_epi hp hf
  have hnew := hy.closed hl hs hd
  rw [ℓ.arr_comp_epi hm hp, ℓ.arr_of_mono hm' hl, ← hy.scale hl hs hd, Arr.comp_mul_id hm,
    ℓ.arr_comp_epi _ ((hy.flat hs hd).epi_mul_id hp), ℓ.arr_of_mono ((hy.flat hs hd).mono_mul_id hm')]
  · simp
  · simpa
  · simp [hm]

section
variable [T.Laws] [Pen.Laws]
include hn hi ha hx

private theorem link_rank [Fintype I] {d} (hd : d ∈ N.D) {t : ℚ} (ht : 0 < t) :
    (N.expand (Y {e})).rankSum ℓ ((ray i e).point d t) = t * N.rankSum ℓ d := by
  rw [Net.rankSum, Net.rankSum, Finset.mul_sum]
  have hs := hn.src.dom
  have hs' := (hx.good hn.src).dom
  refine Finset.sum_congr rfl fun i' _ =>
    (mkPair hy hn hi ha hx hn.src).image_len (mkPair hy hn hi ha hx hn.tgt)
      (by rw [hs, hn.tgt.dom]) (by rw [hs',(hx.good hn.tgt).dom])
      (by rw [hs]; exact hn.f i') (by rw [hs']; exact (hn.f_expands hx i').toHomOn)
      ?_ (by rwa [hs]) ht
  intro u t hu ht
  have hu' := hn.src.all hu
  rw [hs] at hu
  have hv := (ray i e).test_mem hy.toValid (e := e) rfl rfl ht
  rw [(hn.f_expands hx i').eq hu hv,
    scale_arr hy _ (by rw [((hn.f i').on hu).src]; exact hu') (.singleton e) hv,
    (ray i e).test_moment hy.test.toMoments rfl rfl, mul_comm]

omit [C.Ab] [T.Laws] [Pen.Laws] in
private theorem link_mem {d} (hd : d ∈ N.D) {t : ℚ} (ht : 0 < t) :
    (ray i e).point d t ∈ (N.expand (Y {e})).D :=
  (hx.good hn.src).dom.le ((mkPair hy hn hi ha hx hn.src).mem (by rwa [hn.src.dom]) ht)

end

omit hy in
private theorem unbounded {x b c y : ℝ}
    (h : ∀ t : ℚ, 0 < t → t*x ≤ b*(c+t*y)) : x ≤ b*y := by
  by_contra! h'
  obtain ⟨t,hq⟩ := exists_rat_gt (max 0 (b*c / (x-b*y)))
  have hp : (0 : ℝ) < (t : ℝ) := (le_max_left ..).trans_lt hq
  have hx := (div_lt_iff₀ (sub_pos.mpr h')).mp ((le_max_right ..).trans_lt hq)
  have he := h t (by exact_mod_cast hp)
  rw [mul_add, mul_left_comm b t y] at he
  rw [mul_sub] at hx
  exact (not_lt_of_ge (sub_le_iff_le_add.mpr he)) hx

variable [C.Rectangle] [T.Laws] [Pen.Laws]

theorem Input.variation (p : Input ℓ Y) : HasVariation.{u,v} ℓ Y := by
  apply hasVariation_of_steps
  intro I E _ _ σ
  constructor
  · exact fun hn => hn.base Y p.real
  · intro N i hn hi k
    obtain ⟨e, he, ha, hb, hq⟩ := exists_edge N.S .E .E (qb.orthonormal.1 k)
    have hx := p.expansion (D := N.D) he ha hb
    refine ⟨N.expand (Y {e}), e.b, hn.expanded hx, Finset.subset_union_left, ?_, ?_⟩
    · simp [Net.expand, hy.supp (.singleton e)]
    intro x hx' row hr b bound d hd z hz
    have hd' : d + z • HMat.diagId {x} ∈ N.D :=
      hn.domain.add_step hd (by rw [← QMat.sq_unitRow]; exact (QMat.cols_unitRow hx').sq.rat_smul _)
        ((HMat.Step.axis x).rat_smul hz.le)
    have claim (a) := p.link (N.node a) (hn.node a).toSound k e (by rwa [(hn.node a).supp])
      ha hb hq d (by rwa [(hn.node a).dom]) i (by rwa [(hn.node a).supp]) (hn.color hi)
      (row a) (by rw [(hn.node a).supp]; exact hr a)
    choose c hcost using claim
    apply unbounded (c := ∑ a, c a)
    intro t ht
    have bound' := bound _ (link_mem hy hn hi ha hx hd ht) z hz
    have heq : (ray i e).point d t + z • HMat.diagId {x} =
        (ray i e).point (d + z • HMat.diagId {x}) t := by
      simp only [LinkRay.point, LinkRay.base, add_right_comm]
    rw [heq, link_rank hy hn hi ha hx hd' ht, link_rank hy hn hi ha hx hd ht, ← mul_sub] at bound'
    refine bound'.trans_eq (congrArg ((z:ℝ) * b * ·) ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hcost a t

end OAI.NumberTheory.BSD.RADCOM.RankVar
