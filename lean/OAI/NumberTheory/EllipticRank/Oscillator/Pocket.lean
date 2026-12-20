module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sorter
public import OAI.NumberTheory.EllipticRank.Oscillator.Moor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} {p : z.Scope} {n : ℕˢ}

namespace Pier

variable {m : ℕˢ} {A R T : NSA.Obj.{0}}
  (r : Pier z n A (HFin m ×ᵢ R))
  (tag : A ⟶ᵢ T)

@[internal] def pocketKey (i) :=
  ipair (tag (r.addr i)) (ifst (r.guest i))

@[internal] def safe : IPred z.coords :=
  ★[e := r.loc](fun i => Nat.card A ≤ (e i).2.1.val)

variable [HFinite A] [HFinite R] [Testable (Dice n)]

omit [HFinite R] [Testable (Dice n)] in
theorem sorting (d : ℕˢ) (h : m ≤ 2^d) :
    ∃ (π : HPerm z.coords) (q : ℕˢ ⟶ᵢ HPerm z.coords),
      (∀ i, r.addr (π i) = r.addr i) ∧ q 0 = 1 ∧
      (∀ k, ∃ α : HPerm A, (∀ a, tag (α a) = tag a) ∧ ∀ i,
         q (k+1) i = q k i ∨ q (k+1) i = r.boost α (q k i)) ∧
      (∀ i j, i ∈ r.safe → r.pocketKey tag i = r.pocketKey tag j →
        r.addr (q d (π i)) = r.addr (q d (π j))) := by
  have ha : HFinite A := inferInstance
  std_named [e := r.loc] with h ha
  obtain ⟨π,q,a,b,c,g⟩ := Sorter.path e tag d h
  exact ⟨π,q,a,b,c,fun i j s t => (Prod.mk.inj t).elim (g i j s)⟩

omit [Testable (Dice n)] in
theorem safe_solid (p : z.Scope)
    (l : hcard A ≤ m)
    (wide : (hcard A : ℝˢ) / m =ₐ[z.G.v] 0) :
    p.Solid r.safe := by
  have ne : Nonempty (HFin m) := ⟨ifst (r.guest (Classical.choice z.coords_nonempty))⟩
  let n' := m - hcard A
  have dense : (hcard (HFin n') : ℝˢ) / (hcard (HFin m) : ℝˢ) =ₐ[z.G.v] 1 := by
    have v : (hcard (HFin n') : ℝˢ) / (hcard (HFin m) : ℝˢ) =
        1 - (hcard A : ℝˢ) / m := by
      standardize with ne l
      have mp := Fin.pos (Classical.choice ne)
      simp [Nat.cast_sub l,sub_div,show (m:ℝ) ≠ 0 by positivity]
    rw [v]; trop
  obtain ⟨e,g⟩ : ∃ e : HEquiv z.coords (HFin m ×ᵢ (A ×ᵢ R)),
      ∀ i, hcard A ≤ hval (ifst (e i)) → i ∈ r.safe := by
    std_named [loc := r.loc]
    exact ⟨loc.trans ⟨fun x => (x.2.1,x.1,x.2.2), fun x => (x.2.1,x.1,x.2.2), fun _ => rfl,fun _ => rfl⟩,fun _ h => h⟩
  obtain ⟨u,a,b⟩ : ∃ u : HFin n' ⟶ᵢ HFin m,
      Function.Injective u ∧ ∀ x, hcard A ≤ hval (u x) := by
    unfold Function.Injective
    standardize with l
    exact ⟨fun x => ⟨Nat.card A + x.val,by omega⟩, by simp [Fin.val_inj], by simp⟩
  refine solid_chunk e u a dense fun i ⟨x,q⟩ => g i ?_
  rw [← q]; exact b x

variable (P : r.Loom p) (F : Inkpot p A)
    (factor : ∀ a b, tag a = tag b → F.val.val a = F.val.val b)
include factor

theorem play (σ : HPerm z.coords) (α : HPerm A)
    (h : ∀ a, tag (α a) = tag a)
    (k : ∀ i, σ i = i ∨ σ i = r.boost α i) :
    (p.tint σ).image (r.pave P F) ≤ r.pave P F := by
  let s : IPred z.coords := ★(fun i => σ i = i)
  have ms (i) : i ∈ s ↔ σ i = i := by standardize; rfl
  have go (t) (τ : HPerm z.coords) (e : ∀ i, i ∈ t → σ i = τ i)
      (a : (p.tint τ).image (r.pave P F) = r.pave P F) :
      (p.tint σ).image ((p.shade t).image (r.pave P F)) ≤ r.pave P F := by
    rw [(r.solid p).slice σ τ t (fun i g _ => e i g)]
    exact ((p.tint τ).hom.image_mono ((r.pave_addr P F).shade_le t)).trans_eq a
  refine split_test s (go s 1 (fun i b => by rw [HPerm.one_apply]; exact (ms i).mp b)
    (by simp)) (go _ (r.boost α) (fun i b => (k i).resolve_left (by rwa [other_mem,ms] at b))
      (r.pave_boost P α fun a => factor _ _ (h a).symm))

/-- Button for the key (tag, scratch). -/
theorem pocket (d : ℕˢ)
    (hd : z.G.Mod d) (bits : m ≤ 2^d)
    (l : hcard A ≤ m) (wide : (hcard A : ℝˢ) / m =ₐ[z.G.v] 0) :
    p.Buttoned (r.pocketKey tag) (r.pave P F) := by
  obtain ⟨π,q,pre,start,layer,last⟩ := r.sorting tag d bits
  let U := r.pave P F
  let τ := q d * π
  have a := r.pave_addr P F
  have inv : (p.tint τ).image U = U := by
    dsimp only [τ]
    rw [tint_mul,Iso.image_mul,a.tint_fix π pre]
    apply Sub.eq_of_le_of_dim_ge _ ((p.tint _).dim_image _).ge
    refine follow_image hd (fun j => p.tint (q j)) (fun _ => U)
      (by rw [start,tint_one]) fun j _ => ?_
    obtain ⟨α,h,k⟩ := layer j
    refine ⟨p.tint (q (j+1) * (q j)⁻¹), by rw [← tint_mul, inv_mul_cancel_right],
      r.play tag P F factor _ α h (fun i => ?_)⟩
    simpa using k ((q j)⁻¹ i)
  have w : p.Buttoned (fun i => r.addr (τ i)) ((p.tint τ⁻¹).image U) :=
    a.tint_key _ (fun i j h => by simpa using h)
  rw [← inv,tint_inv,Iso.inv_image_image] at w
  exact w.onGood (r.safe_solid p l wide) fun i j g _ e => by
    rw [show τ = q d * π from rfl,HPerm.mul_apply,HPerm.mul_apply]
    exact last i j g e

end Pier
end OAI.NumberTheory.RankCircuits.Butterfly
