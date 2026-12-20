module
public import OAI.NumberTheory.EllipticRank.FW.Ride

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

theorem packed {I : NSA.Obj.{0}} [G.Small I] (H D : V.Sub)
    (f g : I → (V ⟶ₕ V)) (clip : V ⟶ₕ V)
    (h : ∀ i, (f i).image H ≤ D)
    (recover : ∀ i, (g i).comp (f i) = clip)
    (off : ∀ i j, i ≠ j → (g i).comp (f j) = 0)
    (hf : Legal f := by legal) :
    G.res (hcard I) * (clip.image H).dim ≤ D.dim := by
  have t := Sub.peel (fun _ : I => 0) (fun i => (f i).image H)
    (fun _ => (clip.image H).dim) (fun i => by
      refine ⟨V,g i,?_,?_⟩
      · intro j ne _
        rw [Hom.image_le,Hom.ker,← Hom.preimage_comp,off i j ne,Sub.le_iff]
        simp
      · rw [← Hom.image_comp,recover])
  rw [Scale.sum_const] at t
  exact t.trans (Sub.dim_mono (Sub.join_le h))

abbrev R : Color := ★(red)
abbrev B : Color := ★(blue)
abbrev M : Color := ★(mark)
abbrev F : Color := ★(fog)

@[simp] theorem red_blue : R ≠ B := by standardize; decide

namespace Cube

attribute [local legal] Cube.legal_edge

variable {p : ★(Stage)} (a : Cube p V)

theorem pack_in (s : Scene p) (P : Pack a.toSkeleton s) (i) :
    (P.toss i 0).image (a.drop s B) ≤ a.drop s B := by
  have := P.legal_toss
  exact a.drop_in s s B _ _ (P.keeps i)
    (a.ride_natural s s B (P.toss i) (fun k h => (P.natural i k (by standardize with h; exact h)).symm))

theorem small_pack : G.Small (HFin ★(p.n^130)) ∧
    a.N^129 ≤ G.res (hcard (HFin ★(p.n^130))) := by
  have e : ((★(p.n^130):ℕˢ):ℝˢ) = ★(p.N)^130 := by standardize; simp [Stage.N]
  have c : (hcard (HFin ★(p.n^130)):ℝˢ) = ★(p.N)^130 := by standardize; simp [Stage.N]
  unfold N pop
  constructor
  · apply Scale.small_hFin
    rw [e]
    trop only [a.mod_n]
  · rw [c]
    rtrop only [a.mod_n,a.big,stage_pos p]

/-- Bound one step of joint nullity via a Pack.
The tosses preserve the blue drop by naturality. So on that drop
clipped dimension is small by `packed`; clipping also has small
nullity on the red step kernel. -/
theorem joint_paid (s : Scene p) (P : Pack a.toSkeleton s) :
    (a.drop s B ⊓ (a.edge s R).ker).dim ≤ a.signal / a.N^120 := by
  let H := a.drop s B ⊓ (a.edge s R).ker
  have := P.legal_toss
  have := a.small_pack.1
  have h : a.N^129 * (P.clip.image H).dim ≤ a.signal * a.N^3 :=
    (mul_le_mul_of_nonneg_right a.small_pack.2 (Sub.dim_nonneg _)).trans
      ((packed H _ (fun i => P.toss i 0) P.read P.clip (fun i =>
        ((P.toss i 0).image_mono (show H ≤ a.drop s B from inf_le_left)).trans (a.pack_in s P i))
        P.recover P.separates).trans (a.drop_bound s B))
  have k : (H ⊓ P.clip.ker).dim ≤ a.signal / a.N^200 := by
    refine le_trans (Sub.dim_mono ?_) P.miss
    exact inf_le_inf (inf_le_inf inf_le_left le_rfl) le_rfl

  change H.dim ≤ _
  trop only [P.clip.dim_inf_ker_add_image H, h, k, Sub.dim_nonneg (P.clip.image H),
    Sub.dim_nonneg (H ⊓ P.clip.ker), a.signal_pos,a.size]

/-- Joint nullity of the red and blue completions. -/
theorem joint (s : Scene p)
    (state : ★(s.n red = 0 ∧ s.n blue = 0 ∧ s.n fog = p.spec)) :
    (a.drop s B ⊓ (a.ride s R).ker).dim ≤ a.δ := by
  have h := Hom.advance_null _ (a.mod_width R) (fun k => a.edge (s.push R k) R) (by legal)
    (fun k => a.drop (s.push R k) B) (fun k _ => by
      simpa only [Scene.push_add] using a.edge_drop (s.push R k) R B red_blue)
    (a.signal / a.N^120)
    (fun k lt => by
      obtain ⟨P⟩ := a.pack (s.push R k)
        (by standardize with state lt; simp [state.1,lt])
        (by standardize with state; simp [state.2.1])
        (by standardize with state; simp [state.2.2])
      exact a.joint_paid _ P)
  rw [s.push_zero] at h
  refine h.trans ?_
  have t : (width p R : ℝˢ) = ★(p.N)^100 := by standardize; exact p.cast_w
  have u : G.res (width p R) ≤ a.N ^ 101 := by
    unfold N pop; rw [t]
    rtrop only [a.big,a.mod_n,stage_pos p]
  unfold δ
  refine (mul_le_mul_of_nonneg_right u (by trop only [a.signal_pos,a.size])).trans ?_
  trop only [a.signal_pos,a.size]

end Cube
end OAI.NumberTheory.EllipticRank.FW
