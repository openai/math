module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Bell
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Material
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Raw
public import OAI.NumberTheory.HeckeWeil.G.Scaled

/-!
# Ray emission and model attachment in one room

We now use tape registers and frame assignment (`tapeRecode`).
Scale the room to final units. This is the room used both for the
lattice isometry and for the packet conditions; in particular the
boxed shear statement will be an exact equality in that same room.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays.Bell
open OAI.NumberTheory.RankCircuits CT Fan C02
open OAI.NumberTheory.HeckeWeil G AR Ent

variable {D : TPM.Deck E} {M : Tape.WeightPlan} {p : Nat.Primes} {i : ℕ}
  {τ : Type} {Δ : Stamp.Decor τ} (b : Bell D M p i Δ)
  {A B : Reg M.scale} {x x' : Vox p (labels A)} {y : Vox p (labels B)} {u v w : ℝ}

/-- Base web, final units. -/
abbrev finalWeb := b.web.scaled (CT.rate i)⁻¹

def send (z : Vox p (labels A)) : b.finalWeb (tapeRecode M A) :=
  scalePt _ (b.out z)

lemma val_send (z : Vox p (labels A)) : (b.send z).val = b.out z := rfl

lemma send_origin (A : Reg M.scale) : b.send (Vox.origin p (labels A)) = 0 :=
  Rescale.ext (b.out_origin _)

lemma send_like (hx : x.Echo D M N v) (h : x.Like D x') (hx' : x'.Close) :
    b.send x = b.send x' :=
  Rescale.ext (b.out_like hx h hx')

lemma send_eq (hx : x.Echo D M N u) (hx' : x'.Echo D M N v)
    (h : x.Cross D M N x' 0) : b.send x = b.send x' :=
  Rescale.ext (b.out_eq hx hx' h)

lemma send_dist (hx : x.Echo D M N u) (hx' : x'.Echo D M N v)
    (h : x.Cross D M N x' w) :
    dist (b.send x) (b.send x') ^ 2 = w := by
  have : 0 < CT.rate i := rate_pos i
  rw [Scaled.dist_eq, Rescale.factor_eq (by positivity), val_send, val_send,
    mul_pow, b.out_dist hx hx' h]
  field_simp

lemma send_size (hx : x.Echo D M N v) : size (b.send x)^2 = v := by
  rw [size, ← b.send_origin]
  exact b.send_dist hx Vox.echo_origin hx.left

lemma send_center (hx : x.Echo D M N v) : Center (b.send x) :=
  (Scaled.center _).mpr (b.center hx.full)

lemma send_act (hx : x.Echo D M N u) (g : Gate A B) :
    (tapeRecode M).map g.up ▷ᵍ b.send x = b.send (x.act (labelsGate g)) :=
  Rescale.ext (b.out_act hx (labelsGate g))

lemma send_zip (hx : x.Echo D M N u) (hy : y.Echo D M N v) :
    (tapeRecode M).zip A B ▷ᵍ (b.send x ⊗ᵍ b.send y) =
      b.send ((x.tensor y).act (joinGate A B)) :=
  Rescale.ext (b.out_zip hx hy (joinGate A B))

abbrev parts (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    ((labels A).prod (labels B)).Gate ((labels A).prod (labels B)) := g

lemma send_joint (hx : x.Echo D M N u) (hy : y.Echo D M N v)
    (g : Gate (A ×ₑ B) (A ×ₑ B))
    (h : ((x.tensor y).act (parts g)).Like D (x.tensor y)) :
    joint (tapeRecode M) g ▷ᵍ (b.send x ⊗ᵍ b.send y) =
      b.send x ⊗ᵍ b.send y := by
  have hz := (hx.tensor hy).act (joinGate A B)
  let z := (x.tensor y).act (joinGate A B)
  have hz' : (tapeRecode M).map g.up ▷ᵍ b.send z = b.send z := by
    rw [b.send_act hz g]
    exact b.send_like (hz.act _) (h.act (joinGate A B)) hz.close
  rw [joint, Web.act_seq, Web.act_seq, b.send_zip hx hy, hz', ← b.send_zip hx hy]
  exact Web.inv_act ..

lemma sends (hx : x.Echo D M N u) (hy : y.Echo D M N v)
    (f : Value A B) (h : Shears D x y f) :
    Emits (tapeRecode M) (b.send x) f (b.send y) :=
  b.send_joint hx hy (Gate.shear f) h

lemma sends_zero (hx : x.Echo D M N u) (stamp : x.Stamped D) (f : Value A B) :
    Emits (tapeRecode M) (b.send x) f 0 := by
  rw [← b.send_origin]
  exact b.sends hx Vox.echo_origin f (stamp.like_control (shearGate f) (fun _ _ => rfl))

/-- The anchors in this room. -/
def anchor (A : Reg M.scale) (t : ℝ) :=
  b.send (Vox.record p (labels A) t)

open Witt (Digit)

variable {m : Draft M p} (hm : m.Good D) {G : Digit p M}

def image (a : G.Pos) : b.finalWeb (tapeRecode M G.reg) := b.send (hm.has G a).choose

lemma image_eq {a : G.Pos} {z} (hz : m G a z) : b.image hm a = b.send z := by
  have hx := (hm.has G a).choose_spec
  obtain ⟨_,ex⟩ := hm.echo hx
  obtain ⟨_,ez⟩ := hm.echo hz
  have e := hm.cross hx hz
  rw [hm.d2_self] at e
  exact b.send_eq ex ez e

def model : Tape.ModelMaps p (tapeRecode M) b.anchor where
  send := b.image hm
  dist_send {G} a a' := by
    obtain ⟨z,hz⟩ := hm.has G a
    obtain ⟨z',hz'⟩ := hm.has G a'
    obtain ⟨_,ez⟩ := hm.echo hz
    obtain ⟨_,ez'⟩ := hm.echo hz'
    rw [b.image_eq hm hz, b.image_eq hm hz']
    exact b.send_dist ez ez' (hm.cross hz hz')
  center {G} a := by
    obtain ⟨_,ez⟩ := hm.echo (hm.has G a).choose_spec
    exact b.send_center ez
  prod {G H} a a' := by
    obtain ⟨z,hz⟩ := hm.has G a
    obtain ⟨z',hz'⟩ := hm.has H a'
    obtain ⟨_,ez⟩ := hm.echo hz
    obtain ⟨_,ez'⟩ := hm.echo hz'
    rw [b.image_eq hm hz, b.image_eq hm hz', b.send_zip ez ez']
    exact b.image_eq hm (hm.product hz hz')
  pull G {H} g a := by
    obtain ⟨z,hz⟩ := hm.has H a
    obtain ⟨_,ez⟩ := hm.echo hz
    rw [b.image_eq hm hz, b.image_eq hm (hm.pull G g hz)]
    rw [show (labelsGate g.gate).symm = labelsGate g.gate.symm from rfl,
      ← b.send_act ez g.gate.symm]
    exact Web.act_inv ..
  scalar G {_} ht := b.image_eq hm (hm.scalar G ht)

lemma model_send {a : G.Pos} {z} (hz : m G a z) :
    (b.model hm).send a = b.send z :=
  b.image_eq hm hz

variable {F : NF} {v : FinPlace F}
  {m : Draft M v.1}

lemma meets (b : Bell D M v.1 i Δ) (hm : m.Good D)
    {R : Tape.Request F M} {W : Tape.Modulus} {ψ : ℕ → Profile R.B.band}
    {x : Range v.1 (labels (R.reg W))} (c : Caption D v m R W ψ x) :
    Center (b.send (x 1)) ∧ size (b.send (x 1))^2 ≤ R.mass ∧
      Tape.Meets R W v (b.model hm) (fun t => b.send (x t)) := by
  have e := c.good.echo zero_le_one
  rw [one_pow, mul_one] at e
  refine ⟨b.send_center e, (b.send_size e).le, ⟨?_, ?_⟩⟩
  · intro t ht
    exact b.sends_zero (c.good.echo ht.le) (c.good.stamp ht.le) _
  · intro t u ht hu
    obtain ⟨y,hy,hs⟩ := c.shear ht hu
    rw [b.model_send hm hy]
    obtain ⟨_,ey⟩ := hm.echo hy
    exact b.sends (c.good.echo ht.le) ey _ hs

end OAI.NumberTheory.BSD.RADCOM.Rays.Bell
