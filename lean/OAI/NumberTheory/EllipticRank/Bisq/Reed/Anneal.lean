module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Pipe
public import OAI.NumberTheory.RankCircuits.Tunnel.Kiln

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Anneal

variable {g : Scale} {A : Arena g} {V : A.Obj}

private theorem normalize (x y : V.Pt) (q : g.R) (a : 0 < q) :
    (q+1)⁻¹ • (x+y) = (q⁻¹ • x).seg y ((q+1)⁻¹) := by
  flat x y
  rw [max_eq_left (by positivity),
    min_eq_left (inv_le_one_of_one_le₀ (by linarith)), max_eq_left (by positivity)]
  field_simp; ring

private theorem branch (x y : V.Pt) (q : g.R) :
    q⁻¹ • x.seg y (1/2) = (q⁻¹ • x).seg (q⁻¹ • y) (1/2) := by
  flat x y; cash

private theorem undo (x : V.Pt) (q : g.R) (a : 0 < q) :
    q • q⁻¹ • x = x := by
  flat x; rw [max_eq_left a.le,max_eq_left (by positivity)]
  field_simp

private abbrev Node := fixed Bool ×ᵢ Beat ×ᵢ StageRow ×ᵢ Pipe

private def weight (g : Scale) (r) := g.res (count r) + 1

theorem heat (le : gS ≤ g) {p : V.Pt → Prop} (k : Arena.Kiln p)
    (x : StageRow → Pipe → V.Pt) (y : Beat → Pipe → V.Pt)
    (lx : Legal x) (ly : Legal y)
    (s : ∀ r j, count r = 0 → x r j = 0)
    (a : ∀ i j, x (jobRow i full) j = x (row (hval i) 0) j + y i j)
    (m : ∀ i u j, u < full →
      x (jobRow i u) j = (x (jobRow i (u+1)) (below j)).seg
        (x (jobRow i (u+1)) (above j)) (1/2))
    (h : ∀ i j, p (y i j)) (r j) : p (x r j) := by
  have pos t : 0 < weight g t := by unfold weight; rtrop [count_short t]
  have lc : Legal (fun t => g.res (count t)) :=
    Scale.legal_res_of_mod (by legal) (fun t => by trop [count_short t])
  have lw : Legal (weight g) := by unfold weight; legal
  let inv u := (weight g u)⁻¹
  have li : Legal inv := by
    change Legal (fun u => Scale.invNZ (weight g u) (pos u).ne')
    legal

  classical
  let f i u j : Node := ipair (std true) (ipair i (ipair u j))
  let b i u j : Node := ipair (std false) (ipair i (ipair u j))
  let index (n : Node) := ifst (isnd (isnd n))
  let H n := height (index n)
  let load (n : Node) := if ifst n = std false then y (ifst (isnd n)) (isnd (isnd (isnd n)))
    else inv (index n) • x (index n) (isnd (isnd (isnd n)))
  have tf : std true ≠ std false := by standardize; decide
  have vf i u j : load (f i u j) = (weight g u)⁻¹ • x u j := by
    simp [load,f,index,tf,inv]
  have vb i u j : load (b i u j) = y i j := by simp [load,b]
  obtain ⟨i⟩ : Nonempty Beat := by
    have pos : 0 < breaths := QN_pos _
    standardize with pos; exact ⟨⟨0,pos⟩⟩
  rw [← undo (x r j) _ (pos r), ← vf i]
  refine k.smul (k.stack load H (fun _ => True) (by legal) (by legal) (by legal)
    (fun n _ => by unfold H; trop [height_short (index n)]) ?_ _ trivial) _

  have hf i u j : H (f i u j) = height u := by simp [H,f,index]
  have hb i u j : H (b i u j) = height u := by simp [H,b,index]
  intro n _
  obtain ⟨q,t,j,rfl|rfl⟩ : ∃ i t j, n = b i t j ∨ n = f i t j := by
    unfold b f
    standardize; rcases n with ⟨_|_,q,t,j⟩ <;> simp
  · left; rw [vb]; exact h ..
  rcases classify t with l | ⟨i,rfl|⟨u,l,rfl⟩⟩
  · left; rw [vf,s t j l]; exact k.smul (k.const 0) _
  · right
    let u := row (hval i) 0
    have e : weight g (jobRow i full) = weight g u + 1 := by
      have a : count (jobRow i full) = count u + 1 := by simp [u]
      unfold weight
      have m : g.Mod (count u) := by trop [count_short u]
      rw [a,hnatCast_add,hnatCast_one,
        Scale.res_add m (by trop),Scale.res_one]
    refine ⟨f i u j,b i u j,(weight g u + 1)⁻¹,trivial,trivial,
      by rw [hf,hf]; exact before i, by rw [hb,hf]; exact before i,
      by have := pos u; positivity, inv_le_one_of_one_le₀ (by linarith only [pos u]),?_⟩
    rw [vf,vf,vb,a,e]; exact normalize _ _ _ (pos u)
  right
  let v := jobRow i (u+1)
  refine ⟨f i v (below j),f i v (above j),1/2,trivial,trivial,
    by rw [hf,hf]; exact ascend i u l, by rw [hf,hf]; exact ascend i u l, by norm_num, by norm_num,?_⟩
  rw [vf,vf,vf,m i u j l]
  simp only [v,weight,count_job]
  exact branch ..
