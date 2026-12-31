module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Badge.Portrait

/-!
# Display of priced tickets

The interface for a family of badges displayed on one common album of
sights. This is a family of wedge price-value tests realized on positive
data. Compare using Thin (point grades), Weave (slot repetitions) and
Cross (crossings).

A source can display via a target family with prices paid across (possible
positive common scaling, due to a change in the cost unit). In this file
we express just the numerical inequalities.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open DG

/-- Simultaneous display of prices on a gallery of sights.
Proposition means all tickets on the family of badges are priced,
whence the mesh comparisons. -/
def Exhibit {I : Type*} {A : Ac.{0}} (k : ℝ) (v : I → Sight A)
    {G : Graph} (b : I → Badge G) : Prop :=
  ∀ a s, ∃ (Q : Ac.Quiver.{0}) (r : Recorder Q) (_ : r.OK k (s.c k)) (z : Q.cat A)
    (d : ℝ), 0 < d ∧ ∀ i, r.Pays z (v i) (d • (b i).value a s)

lemma Blended.scale {I : Type*} {m : I → Weight} {x : Weight} (h : Blended m x)
    (d : ℝ) :
    Blended (fun i => d • m i) (d • x) := by
  let F : Weight →ₗ[ℝ] Weight := d • .id
  intro s hs hc hq
  refine h (F ⁻¹' s) (hs.preimage ?_) (hc.linear_preimage F) hq
  exact continuous_const.smul continuous_id

namespace Exhibit

variable {I : Type*} {A : Ac.{0}} {k : ℝ} {v : I → Sight A}
  {G : Graph} {b : I → Badge G} (h : Exhibit k v b)
include h

lemma via {H : Graph} {x : I → Badge H} {d} (p : Badge.PaysAcross x b d)
    (pos : 0 < d) : Exhibit k v x := by
  intro a s
  obtain ⟨a',g⟩ := p a
  obtain ⟨Q,r,t,z,e,he,f⟩ := h a' s
  exact ⟨Q,r,t,z,e * d,mul_pos he pos, fun i => by
    rw [← smul_smul, ← g i]
    exact f i⟩

lemma pre {J : Type*} (f : J → I) : Exhibit k (v ∘ f) (b ∘ f) := by
  intro a s
  obtain ⟨_,_,t,_,_,he,g⟩ := h a s
  exact ⟨_,_,t,_,_,he,fun j => g (f j)⟩

lemma thin {J : Type*} (p : J → I) {i} (g : (v i).Thin (fun j => v (p j))) (a s) :
    Blended (fun j => (b (p j)).value a s) ((b i).value a s) := by
  obtain ⟨_,_,t,_,d,hd,f⟩ := h a s
  simpa only [smul_smul,inv_mul_cancel₀ hd.ne',one_smul] using
    (t.thin (f i) (fun j => f (p j)) g).scale d⁻¹

lemma weave {i j} (g : (v i).Weave (v j)) : Badge.Below k (b i) (b j) := by
  intro a s
  obtain ⟨_,_,t,_,d,hd,f⟩ := h a s
  simpa only [smul_smul,inv_mul_cancel₀ hd.ne',one_smul] using
    (t.weave (f i) (f j) g).scale (inv_nonneg.mpr hd.le)

lemma cross {i j l m} {r t u w} (g : (v i).Cross (v j) (v l) (v m) r t u w) (a s) :
    Threads (s.c k)
      (r • (b i).value a s) (t • (b j).value a s)
      (u • (b l).value a s) (w • (b m).value a s) := by
  obtain ⟨_,_,ok,_,d,hd,f⟩ := h a s
  have lem (z : ℝ) (x : Weight) : d⁻¹ • z • d • x = z • x := by
    rw [smul_comm z, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  simpa only [lem] using
    (ok.cross (f i) (f j) (f l) (f m) g).scale (inv_nonneg.mpr hd.le)

end Exhibit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
