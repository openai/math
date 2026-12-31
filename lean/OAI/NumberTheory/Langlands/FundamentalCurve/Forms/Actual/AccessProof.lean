module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Instance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Finite support of coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
  {X : Space k} {L : QC.Line X} {x : X R}

/-- Finite support upstairs for coordinates, relative to support of the point. -/
lemma vec_support (e : L.Frame x) {ι : Type} [Fintype ι] {s : ι → L.sheaf.Sec}
    (hs : QC.Generates s) :
    ∃ t : Set R, t.Finite ∧ ∀ {S} (g : S ⟶ R), Function.Injective g → t ⊆ Set.range g →
      ∀ y, X.map g y = x → ∃ d : L.Frame y, (fun i => g (vec d s i)) = vec e s := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp (span_vec e hs))
  refine ⟨Set.range (vec e s) ∪ Set.range c, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  intro S g hg ht y hy
  let u m := e.coeff (L.sheaf.map g hy m)
  have us (i) : u ((s i).eval y) = vec e s i := by simp [u, vec]
  have ua (m n) : u (m+n) = u m + u n := by simp [u]
  have um (a : S) (m) : u (a • m) = g a * u m := by simp [u]
  have ur (m) : ∃ z, g z = u m := by
    induction m using hs.induction with
    | mem i =>
      rw [us]; exact ht (Or.inl ⟨i, rfl⟩)
    | zero => exact ⟨0, by simp [u]⟩
    | add m n hm hn =>
      obtain ⟨z, hz⟩ := hm
      obtain ⟨w, hw⟩ := hn
      exact ⟨z+w, by rw [map_add, ua, hz, hw]⟩
    | smul a m hm =>
      obtain ⟨z, hz⟩ := hm
      exact ⟨a*z, by rw [map_mul, hz, um]⟩
  choose v hv using ur
  let d : L.sheaf.obj y →ₗ[S] S := {
    toFun := v
    map_add' _ _ := hg (by rw [map_add, hv, hv, hv, ua])
    map_smul' a m := hg (by change _ = g (a * v m); rw [map_mul, hv, hv, um]) }
  have hd (i) : g (d ((s i).eval y)) = vec e s i := (hv _).trans (us i)
  have hcu (i) : ∃ z, g z = c i := ht (Or.inr ⟨i, rfl⟩)
  choose b hb using hcu
  have surj : Function.Surjective d := by
    apply LinearMap.range_eq_top.mp
    refine (Ideal.eq_top_iff_one _).mpr ⟨∑ i, b i • (s i).eval y, ?_⟩
    apply hg
    simp only [map_sum, map_smul, smul_eq_mul, map_mul, hd, hb, hc, map_one]
  have inj := (L.isLine y).injective_of_surjective (HasRank.self S) surj
  exact ⟨⟨.ofBijective d ⟨inj, surj⟩⟩, funext hd⟩

open ED

variable [Curve] [Algebra K0 k] [Theta k] [Valid k] [Good k] [Pieces k]

theorem accessAPI
    (loc : ∀ {X : Space k}, Proper (toPt X) → ∀ {R : CommAlgCat.{0} k} (x : X R),
      ∃ s : Set R, s.Finite ∧
        ∀ {S} (g : S ⟶ R), Function.Injective g → s ⊆ Set.range g → ∃ y, X.map g y = x) :
    Points.AccessAPI k where
  phi_finite_supp p := by
    obtain ⟨q, x, hx⟩ := RPt.frac p
    obtain ⟨s, hs, ht⟩ := loc Valid.proper x
    refine ⟨s, hs, ?_⟩
    intro S g hg hr
    obtain ⟨y, hy⟩ := ht g hg hr
    refine ⟨(q • RPt.of y : RPt S), ?_⟩
    change RPt.map _ _ = _
    rw [map_smul, RPt.map_of, hy]
    exact hx.symm
  coord_finite_supp {R S _ a f _ _} h := by
    change Atom k _ at a
    obtain ⟨x, y, rfl, rfl, b, e, rfl⟩ := h
    obtain ⟨s, hs, hl⟩ := loc a.J.proper x
    obtain ⟨t, ht, hm⟩ := vec_support e (generates_basis b a.generated)
    refine ⟨s, hs, t, ht, ?_⟩
    intro R' S' f' r g h hr hg hsr htg
    obtain ⟨z, hz⟩ := hl r hr hsr
    obtain ⟨d, hd⟩ := hm g hg htg (a.J.space.map f' z) (by rw [← map_comp, h, map_comp, hz])
    refine ⟨_, _, ⟨z, _, rfl, rfl, b, d, rfl⟩, ?_, hd⟩
    change RPt.map r (RPt.of (a.u.app z)) = RPt.of (a.u.app x)
    rw [RPt.map_of, ← a.u.naturality, hz]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
