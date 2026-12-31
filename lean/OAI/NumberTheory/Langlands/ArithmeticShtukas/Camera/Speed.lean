module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.BitRate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Develop

/-!
# Bursts at speed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.Filter LatticeModifications Replay Anchor UV Origin
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {o : Origin l a} {Ω : Plaque S}
    {K : Ac.{0}} [Tensor K] {Store' : Store} {W : Stock K Store'} {x y : K}
    {A : Type} {G : Sweep.Grid}

/-- A schedule that includes every mask decided by a partition.
Intended use is just the parts and Ω. -/
def decided (Q : Finpartition Ω) : Set (Plaque S) := {m | Mask.Decides Q m}

def Speedy (o : Origin l a) (Ω : Plaque S) (q : ℕ → Finpartition Ω) : Prop := by
  classical
  exact ∀ P : Finpartition Ω, ∃ c : ℕ → Plaque S, (∀ n, c n ≤ Ω) ∧
    Tendsto (fun n => area (c n)) atTop (𝓝 0) ∧
    ∀ s : Slide o Ω, ∃ k : ℕ, ∀ᶠ n in atTop, ∀ b ⊆ decided (q n ⊓ P),
      ∃ h : Burst s b (c n), h.cols.parts.card ≤ n ^ k

theorem Speedy.rapid {q : ℕ → Finpartition Ω} (hq : Speedy o Ω q)
    {n : ℕ → ℕ} (large : Tendsto n atTop atTop) :
    Rapid o Ω (fun t => decided (q (n t))) n := by
  classical
  intro D b d
  obtain ⟨P,hP⟩ : ∃ P : Finpartition Ω, ∀ m ∈ b, Mask.Decides P m :=
    ((eventually_all_finset b).mpr (fun _ _ => Mask.eventually_decides Ω _)).exists
  obtain ⟨c,sub,tiny,h⟩ := hq P
  choose k burst using fun s : D => h s.val
  let e := Finset.univ.sup k
  refine ⟨c ∘ n, fun t => sub _, tiny.comp large, ?_⟩
  have r : ∀ᶠ t in atTop, ∀ s : D,
      ∃ h : Burst s.val (b ∪ decided (q (n t))) (c (n t)), h.cols.parts.card ≤ (n t) ^ k s := by
    refine eventually_all.mpr fun s => (large.eventually (burst s)).mono fun t ht =>
      ht _ ?_
    rintro m (left|right)
    · exact (hP m left).mono inf_le_right
    · exact Mask.Decides.mono right inf_le_left
  filter_upwards [r,large.eventually (eventually_ge_atTop 1),
    large.eventually (bits_eventually (d * Fintype.card D) e)] with t ht ht1 bit
  choose h lo using ht
  refine ⟨⟨sub _,h⟩, le_trans ?_ bit⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Fintype.card_sigma, ← Finset.card_univ,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Fintype.card_coe]
  exact (lo s).trans (Nat.pow_le_pow_right ht1 (Finset.le_sup (f := k) hs))

open scoped Pointwise in
def Frame (u v w : Plaque S) : Prop :=
  (closure (u : Set (Offset S.n F)))⁻¹ * closure (v : Set (Offset S.n F)) ⊆
    interior (w : Set (Offset S.n F))

open scoped Pointwise in
lemma frame {f g : Pose l} {w : Plaque S} :
    (port f g).Inside w ↔ Frame f.u g.u w := by
  constructor
  · rintro h _ ⟨x,hx,y,hy,rfl⟩
    simpa using h (x⁻¹) hx y hy
  · exact fun h x hx y hy => h ⟨x⁻¹,Set.inv_mem_inv.mpr hx,y,hy,rfl⟩

lemma frame_inf {u v w w' : Plaque S} (h : Frame u v w) (h' : Frame u v w') :
    Frame u v (w ⊓ w') := by
  change _ ⊆ interior ((w : Set (Offset S.n F)) ∩ (w' : Set (Offset S.n F)))
  rw [interior_inter]
  exact Set.subset_inter h h'

lemma burst {P : Finpartition Ω} (s : Slide o Ω)
    (r : Finpartition s.t.f.u) (j : Finpartition s.t.g.u)
    {c : Plaque S}
    (h : ∀ x ∈ r.parts, ∀ y ∈ j.parts,
      Frame x y c ∨ ∃ w ∈ P.parts, Frame x y w)
    {b} (hb : b ⊆ decided P) : ∃ v : Burst s b c, v.cols = j := by
  refine ⟨⟨r,j,fun x hx y hy => ?_⟩,rfl⟩
  have g := s.t.ok.shrink (r.le hx) (j.le hy)
  rcases h _ hx _ hy with low | ⟨w,hw,yes⟩
  · exact Or.inl { g with inside := frame.mpr low }
  · refine Or.inr ⟨s.m ⊓ w,inf_le_left,?_,
      { g with inside := frame.mpr (frame_inf (frame.mp g.inside) yes) }⟩
    exact fun m hm => (hb hm w hw).imp (inf_le_right.trans ·) (·.mono_left inf_le_right)

theorem speedy (o : Origin l a) {q : ℕ → Finpartition Ω}
    (collar : Plaid.Collar Ω q) : Speedy o Ω q := by
  classical
  intro P
  obtain ⟨c,h,t,per⟩ := collar P
  refine ⟨c,h,t,fun s => ?_⟩
  obtain ⟨k,p⟩ := per _ _ (frame.mp (s.t.ok.mono s.le).inside)
  refine ⟨k, p.mono ?_⟩
  rintro n ⟨r,j,_,low,w⟩ b hb
  obtain ⟨v,e⟩ := burst s r j w hb
  exact ⟨v, by rwa [e]⟩
