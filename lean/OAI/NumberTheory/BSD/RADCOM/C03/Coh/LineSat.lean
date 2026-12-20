module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineStrict
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

/-!
# Lines, saturation and degrees

Twisting by a common line (not necessarily invertible) preserves
rational cuts, and preserves poles of rational maps.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Line
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B L : W.C.Ob} {X : W.G.Cut}
  {g : W.G.Arr} (l : W.Line L)
include l

theorem host_mul : W.Host (L * A) X ↔ W.Host A X := by
  constructor
  · rintro ⟨a,x⟩
    rw [l.eta_ob] at x
    exact ⟨l.bundle_mul.mp a, x⟩
  · rintro ⟨a,x⟩
    exact ⟨l.bundle_mul.mpr a, by rwa [l.eta_ob]⟩

theorem reg (x : W.Reg A X) : W.Reg (L * A) X := by
  have h := l.bundle.reg_full.mul x
  rwa [l.eta, full_one, one_mul] at h

theorem sat_mul (x : W.Reg A X) :
    W.sat (L * A) X = L.full * W.sat A X := by
  have h := x.sat_full_mul l.bundle
  rwa [l.eta, full_one, one_mul] at h

theorem deg_mul (x : W.Reg A X) :
    W.deg (L * A) X = W.deg A X + W.d L * len X := by
  have h := x.deg_full_mul l.bundle
  rwa [l.eta, full_one, one_mul, l.r, one_mul] at h

theorem pre_mul (x : W.Reg A X) :
    W.pre (L * A) X = L * W.pre A X := by
  rw [Coh.pre, Coh.pre, l.sat_mul x, l.mul_sub x.sat_le]

theorem post_mul (x : W.Reg A X) :
    W.post (L * A) X = L * W.post A X := by
  rw [Coh.post, Coh.post, l.sat_mul x, l.mul_quot x.sat_le]

theorem inc_mul (x : W.Reg A X) :
    W.inc (L * A) X = L.id * W.inc A X := by
  rw [Coh.inc, Coh.inc, l.sat_mul x, l.mul_incl x.sat_le]

theorem proj_mul (x : W.Reg A X) :
    W.proj (L * A) X = L.id * W.proj A X := by
  rw [Coh.proj, Coh.proj, l.sat_mul x, l.mul_proj x.sat_le]

theorem visible (x : W.Visible A X) : W.Visible (L * A) X :=
  ⟨l.host_mul.mpr x.toHost, closure_mono (fun _ h => l.reg h) x.mem_closure⟩

theorem rational (h : W.Rational A B g) : W.Rational (L * A) (L * B) g where
  left := l.bundle_mul.mpr h.left
  right := l.bundle_mul.mpr h.right
  on := by rw [l.eta_ob, l.eta_ob]; exact h.on
  graph := by rw [← l.mul_plus]; exact l.reg h.graph

theorem pole_mul (h : W.Rational A B g) :
    W.pole (L * A) (L * B) g = W.pole A B g := by
  rw [pole, pole, ← l.mul_plus, l.d_mul, l.deg_mul h.graph,
    len_graph, h.on.src, W.rk_eta, add_sub_add_right_eq_sub]

theorem comm (h : W.Comm A B) : W.Comm (L * A) (L * B) := by
  constructor
  rw [l.eta_ob]
  exact l.rational h.toRational

theorem formGap_mul (h : W.Comm A B) :
    W.formGap (L * A) (L * B) = W.formGap A B := by
  rw [formGap, formGap, l.eta_ob, l.pole_mul h.toRational]

theorem domain_mul (h : W.Rational A B g) :
    W.domain (L * A) (L * B) g = L * W.domain A B g := by
  have := h.graph.sat_le
  rwₒ [domain, domain, ← l.mul_plus, l.sat_mul h.graph, ← l.mul_fst,
    map_id_mul, l.mul_sub]

end OAI.NumberTheory.BSD.RADCOM.Coh.Line
