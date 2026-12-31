module

public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.ReadProduct
import OAI.NumberTheory.Langlands.Bose.Stage.LocalLabel
import OAI.NumberTheory.Langlands.Bose.Lens.LensSheet

/-! # Completing the read API -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Analysis.Langlands

open Tensor
open _root_.MeasureTheory Filter Topology


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]

theorem Stage.limit (σ : Stage Space K)
    {ι} {l : Filter ι} [l.NeBot] {α : Type}
    (F : SFormat Space α) (G : ι → SFormat Space α) (fmt : ∀ i, F.fmt = (G i).fmt)
    (lim : ∀ a, Tendsto (fun i => (G i).score a) l (𝓝 (F.score a)))
    (v : α → K) {c : EReal} (h : ∀ᶠ i in l, σ.p.total (G i) v ≤ c) :
    σ.p.total F v ≤ c := by
  refine iSup_le fun t => iSup_le fun bt => ?_
  let f := Function.Embedding.subtype (· ∈ t)
  change wExtend (σ.p.score (F.pull f).fmt (v ∘ f) (F.pull f).score) ≤ _
  rw [← σ.sheet.finite]
  have cont : Tendsto (fun d : ℝ => c + d) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    induction c with
    | top => simp
    | bot => simp
    | coe r =>
      simpa using EReal.tendsto_coe.mpr ((tendsto_id (α := ℝ) (x := 𝓝 0)).const_add r)
  refine ge_of_tendsto cont ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have ea : ∀ᶠ i in l, ∀ j, F.score (f j) ≤ (G i).score (f j) + d := by
    rw [eventually_all]
    intro j
    exact ((lim _).add_const d).eventually (le_mem_nhds (lt_add_of_pos_right _ hd))
  obtain ⟨i, ei, hi⟩ := (ea.and h).exists
  have k := σ.sheet.box_le (G i) v f (by
    rw [← fmt]; simpa [f])
  refine (σ.sheet.mono ?_ _ d (fun j _ => ei j)).trans (add_le_add (k.trans hi) le_rfl)
  simp [fmt i]

theorem Stage.tap_limit (σ : Stage Space K) (s : Back Space K A)
    (a : Space) (b : ℝ) (y : A) {c : EReal}
    (h : ∀ d, d < b → bill σ.p s (tap σ.b (a, d) y) ≤ c) :
    bill σ.p s (tap σ.b (a, b) y) ≤ c := by
  induction s using Sheet.inductionOn with | mk F g =>
    simp only [bill, tap, Back.applyTo, Sheet.zipWith_mk, σ.sheet.cost_mk] at *
    refine σ.limit (l := 𝓝[<] b) _
      (fun d => F.prod (.single a fun n : ℕ => n*(d/σ.b))) (fun _ => rfl) ?_ _
      (eventually_nhdsWithin_of_forall h)
    intro j
    simp only [SFormat.prod_score, SFormat.single_score]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_id.div_const _))

variable {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A}
  {y : A} {f : Space → ℝ}

theorem Read.tap (h : Read σ s x y f)
    {a : AffineEnd Space} (ha : aff a ≤ f) :
    Taps σ s x y a := by
  rcases a with ⟨a, b⟩
  intro z
  rw [mul_right_comm x, ← bill_adjoin]
  apply σ.tap_limit
  intro d l
  let F := Fan.single (a, d)
  have lt (z) : F.prof z < f z :=
    lt_of_lt_of_le (by simpa [F, aff]) (ha z)
  have hp := h.fan (lt 0)
  rw [excess_zero _ (fun z => (lt z).le), pays_zero, Fan.sheet_single] at hp
  rw [bill_adjoin, mul_right_comm x]
  exact hp z

theorem Read.lens (hd : σ.Euclidean) (h : Read σ s x y f)
    {l : Lens Space} (v : l.Valid (f 0)) :
    Integrable (fun z => l.profile f z - f z) (beta σ.b) ∧
    Read σ s (x * l.sheet σ.b y) y (l.profile f) ∧
    Pays σ.p s x (l.sheet σ.b y)
      (∫ z, l.profile f z - f z ∂beta σ.b) := by
  induction l using Lens.inductionOn with
  | nil => simpa [pays_zero] using And.intro h (Free.one (p := σ.p) (s := s) (x := x))
  | cons m l ih =>
    obtain ⟨⟨vm, lm⟩, vl⟩ := Lens.valid_cons.mp v
    obtain ⟨i, r, p⟩ := ih vl
    have gap : Gap m.profile (l.profile f) :=
      ⟨m.pl, r.pl, lm.trans_le (l.le_profile f _)⟩
    have eq : (fun z => (l.cons m).profile f z - f z) =
        (fun z => (l.profile f z - f z) + delta m.profile (l.profile f) z) := by
      ext; rw [Lens.profile_cons, delta]; ring
    rw [eq, Lens.sheet_cons, mul_comm (m.sheet ..), ← mul_assoc,
      integral_add i (gap.int _)]
    exact ⟨i.add (gap.int _), Read.max hd ((m.read hd).left _) (r.right _),
      p.append (r.pay vm gap.lt)⟩

theorem Stage.readLaw (hd : σ.Euclidean) (s : Back Space K A) :
    ReadLaw σ.p σ.τ σ.b s where
  mono h := Read.mono h
  max := Read.max hd
  zero _ := Read.zero hd
  scalar _ := Read.scalar hd
  add h k := Read.add hd h k
  neg := Read.neg hd
  smul := Read.smul hd
  prod := Read.prod hd
  frobenius h n hn c := Read.frob hd h n hn (CutOK.of_char c)
  tap_del a y := σ.tap_del s y a
  tap_read a y := (σ.tap_self s y a).read hd
  tap_free h _ ha := (Read.tap (σ := σ) h ha).free
  mask_del _ v _ := Mask.del hd v
  mask_read m _ _ := m.read hd
  lens_pay h _ v := (Read.lens hd h v).2.2
  label_del := σ.label_del s
  label_self := σ.label_self s
  label_hull := σ.label_hull s
  label_compute φ _ _ f _ _ h _ _ g hg := σ.label_compute s φ _ g f h hg
  label_read φ z f y h d hc := (σ.label_tap s φ z f y h d hc).read hd

abbrev stage [SheetAPI] {p : Price Space K} {τ} (hp : p.MetricLaw τ) (na : τ.side = 0)
    {b : ℝ} (hb : 0 < b) : Stage Space K :=
  ⟨p, τ, b, hb, hp.toLaw, hp.sheet, Price.flatGap_dist hp.gap_eq, na⟩

theorem euclidean [SheetAPI] {p : Price Space K} {τ} (hp : p.MetricLaw τ) (na : τ.side = 0)
    {b : ℝ} (hb : 0 < b) : (stage hp na hb).Euclidean :=
  funext fun v => (hp.gap_eq 0 v).trans (dist_zero_left v)

theorem readAPI_of_sheet [SheetAPI] : ReadAPI where
  law hp na _ hb _ _ _ s := Stage.readLaw (euclidean hp na hb) s

end OAI.NumberTheory.Langlands.Bose
