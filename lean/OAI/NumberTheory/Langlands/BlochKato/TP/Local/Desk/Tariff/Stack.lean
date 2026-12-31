module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Swing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint

/-! # Combining tariffs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {i : ℕ} {f : Film} {c d : D.U}
variable {S : Type} [AddCommGroup S] [Module ℝ S]

namespace Tariff

variable {F G : Shape D.B S} {s : S}

theorem meet (h : Tariff F i f c s) (k : Tariff G i f c s) :
    Tariff (F.meet G) i f c s :=
  ⟨h.int, fun hr _ hi _ _ _ hv => ⟨h.move hr hi hv.1,k.move hr hi hv.2⟩⟩

theorem flat (s : S) (hint : Integral f) (h : ∀ r : ℝ, 0 ≤ r → D.Ok (D.T i f r) (r • c)) :
    Tariff (.flat D.B S) i f c s :=
  ⟨hint, fun hr _ _ _ _ _ hv =>
    D.B.static_mul_mem_wire (h _ hr).static (h _ hr).mem hv⟩

variable [Lattice S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

theorem pay (hf : F.Regular) {p : S → D.U} (hp : Shape.Rate p)
    (hs : 0 ≤ s) (h : Tariff F i f (c - p s) s) : Tariff (F.pay p) i f c s := by
  refine ⟨h.int,?_⟩
  intro r hr I hi u t v hv
  rw [Shape.pay_level] at *
  refine hf.mono le_rfl ?_ le_rfl (h.move hr hi hv)
  rw [smul_sub r c _, ← add_sub_add_comm]
  refine sub_le_sub le_rfl ((hp.add_pos _ _).trans ?_)
  rw [posPart_of_nonneg (smul_nonneg hr hs),hp.scale hr hs]

theorem unary {t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hint : Integral f)
    (h : ∀ r : ℝ, 0 ≤ r → D.Ok (D.T i f r) (r • (c - t • d))) :
    Tariff (.unary D.B d) i f c t :=
  pay (Shape.flat_regular D.closed) (Shape.rate_smul hd) ht (flat t hint h)

theorem change {S' : Type} [AddCommGroup S'] [Module ℝ S']
    [Lattice S'] [IsOrderedAddMonoid S'] [PosSMulMono ℝ S']
    (hf : F.Regular) {p : S' → S} (hp : Shape.Rate p)
    {s : S'} (hs : 0 ≤ s) (h : Tariff F i f c (p s)) :
    Tariff (F.change p) i f c s := by
  refine ⟨h.int,?_⟩
  intro r hr I hi u t v hv
  rw [Shape.change_level] at *
  refine hf.mono le_rfl le_rfl ((hp.add_pos _ _).trans ?_) (h.move hr hi hv)
  rw [posPart_of_nonneg (smul_nonneg hr hs),hp.scale hr hs]

private theorem tri_move {v a : D.R} {X Y X' Y' : ℝ → AddSubgroup D.R} {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : Antitone X') (hy : Antitone Y')
    (h : ∀ r, ∀ v ∈ X r, a*v ∈ X' (s+r))
    (k : ∀ r, ∀ v ∈ Y r, a*v ∈ Y' (t+r))
    (hv : v ∈ tri X Y u) :
    a*v ∈ tri X' Y' (s+t+u) := by
  obtain ⟨hv,hw,hm⟩ := mem_tri.mp hv
  have h1 : a*v ∈ X' s := by simpa using h _ _ hv
  have h2 : a*v ∈ Y' t := by simpa using k _ _ hw
  refine mem_tri.mpr ⟨hx hs h1,hy ht h2, fun i j _ _ hij => ?_⟩
  rcases le_total i s with hi|hi
  · exact AddSubgroup.mem_sup_left (hx hi h1)
  rcases le_total j t with hj|hj
  · exact AddSubgroup.mem_sup_right (hy hj h2)
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp
    (hm _ _ (sub_nonneg.mpr hi) (sub_nonneg.mpr hj) (by linarith))
  rw [mul_add]
  exact AddSubgroup.add_mem_sup (by simpa using h _ _ hx) (by simpa using k _ _ hy)

theorem joint {F G : Shape D.B (S × ℝ)} (hf : F.Regular) (hg : G.Regular) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : Tariff F i f c (s,t)) (k : Tariff G i f c (s,u)) :
    Tariff (F.joint G) i f c (s,t+u) := by
  refine ⟨h.int,?_⟩
  rintro r hr I hi d ⟨w,z⟩ v hv
  change _ ∈ (F.joint G).level I _ (r • s + w,r*(t+u)+z)
  rw [mul_add]
  rw [Shape.joint_level] at hv ⊢
  exact tri_move (mul_nonneg hr ht) (mul_nonneg hr hu)
    (fun _ _ h => hf.mono le_rfl le_rfl ⟨le_rfl,h⟩)
    (fun _ _ h => hg.mono le_rfl le_rfl ⟨le_rfl,h⟩)
    (fun _ _ v => h.move hr hi v) (fun _ _ v => k.move hr hi v) hv

theorem triangle {F G : Shape D.B ℝ} (hf : F.Regular) (hg : G.Regular) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : Tariff F i f c t) (k : Tariff G i f c u) :
    Tariff (F.triangle G) i f c (t+u) := by
  refine ⟨h.int,?_⟩
  intro r hr I hi d z v hv
  rw [Shape.triangle_level] at hv ⊢
  rw [smul_add]
  exact tri_move (mul_nonneg hr ht) (mul_nonneg hr hu)
    (fun _ _ => hf.mono le_rfl le_rfl) (fun _ _ => hg.mono le_rfl le_rfl)
    (fun _ _ v => h.move hr hi v) (fun _ _ v => k.move hr hi v) hv

end Tariff
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
