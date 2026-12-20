module
public import OAI.NumberTheory.BSD.RADCOM.C13.Center.Degree
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational

/-!
# Moving centers

For a single marker move, the two widths admit doubling rows from
a common half-width (centered at midpoint, with a negative twist).
Composing one inverse with the other row gives a rational iso, with
pole at most a constant times squared displacement, specializing to
isos as well. The generic and local comparisons are natural in
the respective pencil modules.

Compose to move any finite set of markers, then subdivide to make
the pole estimate as small as desired.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Center
open Sheet

variable {T : Tower} {W : Coh} {α I : Type}

structure Route (v : α → W.Place) (F : I → Pen T W.C)
    (Q R : HMat ℕ) (cost : I → ℝ) (s : I → W.G.Arr) : Prop where
  specIso (i) : W.SpecIso v ((F i).obj Q) ((F i).obj R) (s i)
  rational (i) : W.Rational ((F i).obj Q) ((F i).obj R) (s i)
  pole (i) : W.pole ((F i).obj Q) ((F i).obj R) (s i) ≤ cost i
  natural (i j : I) {f} : (F i).gen.Hom (F j).gen f →
    s j ⊚ f Q = f R ⊚ s i
  natural_red (i j : I) (k : α) {h f} : 0 ≤ h →
    ((F i).red (v k) h).Hom ((F j).red (v k) h) f →
    (v k).shadow h ((F j).obj Q) ((F j).obj R) (s j) ⊚ f Q =
      f R ⊚ (v k).shadow h ((F i).obj Q) ((F i).obj R) (s i)

private lemma square_comp {C : Sheet} {f g h a b a' b' : C.Arr}
    (h₁ : a' ⊚ f = g ⊚ a) (h₂ : b' ⊚ g = h ⊚ b) :
    (b' ⊚ a') ⊚ f = h ⊚ (b ⊚ a) := by
  rw [Arr.comp_assoc, h₁, ← Arr.comp_assoc, h₂, Arr.comp_assoc]

private lemma square_inv {C : Sheet} {f g a a' : C.Arr}
    (h₁ : a' ⊚ f = g ⊚ a) (i : a.Iso) (i' : a'.Iso)
    (src : a.tgt = g.src) (tgt : f.tgt = a'.src) :
    a'.inv ⊚ g = f ⊚ a.inv := by
  refine i.epi.cancel (by exact src) (by wt) ?_
  rw [Arr.comp_assoc, ← h₁, ← Arr.comp_assoc, i'.inv_comp, Arr.id_comp tgt,
    Arr.comp_assoc, i.inv_comp, Arr.comp_id]
  simpa using congrArg Arr.src h₁

variable [W.Strict]
variable {v : α → W.Place} {F : I → Pen T W.C} {Q R R' : HMat ℕ}

lemma Route.trans (hv : ∀ k, (v k).Extended) {s s' cost cost' cost''}
    (h : Route v F Q R cost s) (h' : Route v F R R' cost' s')
    (eq : ∀ i, cost'' i = cost i + cost' i) :
    Route v F Q R' cost'' (fun i => s' i ⊚ s i) where
  specIso i := (h'.specIso i).comp (h.specIso i) hv
  rational i := (h'.rational i).comp (h.rational i)
  pole i := by
    rw [eq, add_comm]
    exact ((h'.rational i).pole_comp (h.rational i)).trans (add_le_add (h'.pole i) (h.pole i))
  natural i j {f} hf := square_comp (h.natural i j hf) (h'.natural i j hf)
  natural_red i j k {z f} hz hf := by
    rw [(h'.specIso i).shadow_comp (h.specIso i) k (hv k) hz,
      (h'.specIso j).shadow_comp (h.specIso j) k (hv k) hz]
    exact square_comp (h.natural_red i j k hz hf) (h'.natural_red i j k hz hf)

lemma Route.refl (v : α → W.Place)
    (mem : ∀ i, Q ∈ (F i).dom) (bun : ∀ i, W.Bundle ((F i).obj Q)) :
    Route v F Q Q 0 (fun i => (W.η.ob ((F i).obj Q)).id) where
  specIso i := (W.isom_id (bun i)).specIso v
  rational i := (W.integral_id (bun i)).rational
  pole i := (W.integral_id (bun i)).pole_zero.le
  natural i j {f} hf := by
    have on := hf.on ⟨mem i, mem j⟩
    exact (Arr.id_comp on.tgt).trans (Arr.comp_id on.src).symm
  natural_red i j k {z f} hz hf := by
    have on := hf.on ⟨mem i, mem j⟩
    rw [((v k).specializes_id hz (bun i)).shadow, ((v k).specializes_id hz (bun j)).shadow]
    exact (Arr.id_comp on.tgt).trans (Arr.comp_id on.src).symm

private lemma square_rows {C : Sheet} {G H : Pen T C} {f} (hf : G.Hom H f)
    (hQ : Q ∈ G.dom ∩ H.dom) (hR : R ∈ G.dom ∩ H.dom) (hR' : R' ∈ G.dom ∩ H.dom)
    {s t s' t'} (p : T.Pencil (R-Q) s t) (p' : T.Pencil (R'-Q) s' t')
    (g : (G.rowMap Q R s t).Iso) (h : (H.rowMap Q R s t).Iso) :
    (H.rowMap Q R' s' t' ⊚ (H.rowMap Q R s t).inv) ⊚ f R =
      f R' ⊚ (G.rowMap Q R' s' t' ⊚ (G.rowMap Q R s t).inv) := by
  have := hf.on hQ
  have := hf.on hR
  exact square_comp (square_inv (hf.rowMap hQ hR p.left p.right) g h (by wt) (by wt))
    (hf.rowMap hQ hR' p'.left p'.right)

variable [T.Laws] [Pen.Steps]
variable {d : ℕ} {Y : Fin d → ℕ} {l : ℕ}

private structure Row (v : α → W.Place) (G : Pen T W.C) (Q R : HMat ℕ) (s t : T.A)
    extends W.SpecIso v (G.obj Q ⊞ G.obj Q) (G.obj R) (G.gen.rowMap Q R s t) where
  integral : W.Integral (G.obj Q ⊞ G.obj Q) (G.obj R) (G.gen.rowMap Q R s t)
  shadow (k : α) {h} : 0 ≤ h →
    (v k).shadow h (G.obj Q ⊞ G.obj Q) (G.obj R) (G.gen.rowMap Q R s t) =
      (G.red (v k) h).rowMap Q R s t

private lemma Vertical.row {G : Pen T W.C} {ρ D c} (e : Vertical Y l G ρ D c)
    (v : α → W.Place) (doub : Double Y l Q R) {s t} (p : T.Pencil (R-Q) s t) :
    Row v G Q R s t := by
  have a := e.bun (e.mem (doub.left e.frame))
  have b := e.bun (e.mem (doub.right e.frame))
  have on := G.rowMap_on Q R s t
  have int := W.integral_eta (a.plus a) b on
  refine ⟨?_, by rw [← eta_row]; exact int, ?_⟩
  · rw [← eta_row]
    exact Coh.SpecIso.of_specializes (a.plus a) b int.on (e.iso_row doub p)
      (fun k _ hp => ⟨_, (v k).specializes_arr hp (a.plus a) b on,
        e.red_iso_row _ hp doub p⟩)
  · intro k h hp
    rw [← eta_row, ((v k).specializes_arr hp (a.plus a) b on).shadow, red_row _ _ a]

variable (hv : ∀ k, (v k).Extended)
variable {ρ D c : I → ℝ} (vert : ∀ i, Vertical Y l (F i) (ρ i) (D i) (c i))

include hv vert

private lemma via_rows (h : Double Y l Q R) (h' : Double Y l Q R')
    {cost : I → ℝ}
    (eq : ∀ i, W.d ((F i).obj R) - 2 * W.d ((F i).obj Q) = cost i) :
    ∃ r, Route v F R R' cost r := by
  obtain ⟨s,t,p⟩ := T.exists_pencil h.step
  obtain ⟨s',t',p'⟩ := T.exists_pencil h'.step
  have L i := (vert i).row v h p
  have U i := (vert i).row v h' p'
  have LI i := (L i).toSpecIso.inv hv
  have LR i := (L i).integral.rational.inv (L i).iso
  have q i := (vert i).mem (h.left (vert i).frame)
  have r i := (vert i).mem (h.right (vert i).frame)
  have r' i := (vert i).mem (h'.right (vert i).frame)
  refine ⟨_, fun i => (U i).toSpecIso.comp (LI i) hv,
    fun i => (U i).integral.rational.comp (LR i), ?_, ?_, ?_⟩
  · intro i
    refine ((LR i).pole_postcomp_le (U i).integral).trans_eq ?_
    rw [(L i).integral.rational.pole_inv (L i).iso, (L i).integral.pole_zero,
      zero_add, W.d_plus, ← two_mul, eq]
  · intro i j f hf
    exact square_rows hf ⟨q i,q j⟩ ⟨r i,r j⟩ ⟨r' i,r' j⟩ p p' (L i).iso (L j).iso
  · intro i j k z f hz hf
    rw [(U j).shadow_comp (LI j) k (hv k) hz,
      (U i).shadow_comp (LI i) k (hv k) hz,
      (L j).shadow_inv k (hv k) hz, (L i).shadow_inv k (hv k) hz,
      (U j).shadow k hz, (U i).shadow k hz, (L j).shadow k hz, (L i).shadow k hz]
    apply square_rows hf ⟨q i,q j⟩ ⟨r i,r j⟩ ⟨r' i,r' j⟩ p p'
    · rw [← (L i).shadow k hz]
      exact (L i).shadow_iso k hz
    · rw [← (L j).shadow k hz]
      exact (L j).shadow_iso k hz

variable {a t u : Fin d → ℚ} (frame : Frame Y l) (ha : Pos a)

include frame ha

private lemma move {j} (h : Neighbor t u j) :
    ∃ s, Route v F (width Y l a t 0) (width Y l a u 0)
      (fun i => volume a * c i * ((a j : ℝ) * ((u j : ℝ) - t j)^2) / 4) s := by
  let m := fun k => (t k + u k)/2
  have mt : Neighbor m t j := by
    intro k hk; dsimp [m]; rw [h k hk]; ring
  have mu : Neighbor m u j := fun k hk => (mt k hk).trans (h k hk)
  let r := -(a j * (u j - t j)^2) / 4
  have rt := frame.double_half ha mt r
  have ru := frame.double_half ha mu r
  rw [show r + a j * (t j - m j)^2 = 0 by unfold r m; ring] at rt
  rw [show r + a j * (u j - m j)^2 = 0 by unfold r m; ring] at ru
  apply via_rows hv vert rt ru
  intro i
  rw [(vert i).degree_half ha, (vert i).degree ha, (vert i).degree ha]
  unfold r; push_cast; ring

/-- Approximate rational comparisons along finer subdivisions.
The costs (pole bounds) tend to zero. -/
lemma route (n : ℕ) (t : Fin d → ℚ) : ∀ u : Fin d → ℚ,
    ∃ s, Route v F (width Y l a t 0) (width Y l a u 0)
      (fun i => volume a * c i * (sqd a t u) / 4 / 2^n) s := by
  induction n generalizing t with
  | zero =>
    refine along t ?_ ?_
    · simp only [sqd_self, Rat.cast_zero, mul_zero, zero_div]
      have mem i := (vert i).width_mem ha t 0
      exact ⟨_, .refl v mem (fun i => (vert i).bun (mem i))⟩
    · rintro m u j h hm ⟨_,r₁⟩
      obtain ⟨_,r₂⟩ := move hv vert frame ha h
      refine ⟨_, r₁.trans hv r₂ ?_⟩
      intro i
      rw [sqd_next a h hm]; push_cast; ring
  | succ n ih =>
    intro u
    obtain ⟨m,h₁,h₂⟩ := sqd_mid a t u
    obtain ⟨_,r₁⟩ := ih t m
    obtain ⟨_,r₂⟩ := ih m u
    refine ⟨_, r₁.trans hv r₂ ?_⟩
    intro i
    rw [h₁, h₂, pow_succ]
    push_cast; ring

end OAI.NumberTheory.BSD.RADCOM.C13.Center
