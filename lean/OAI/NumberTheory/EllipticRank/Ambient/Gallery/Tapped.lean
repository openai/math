module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cable
public import OAI.NumberTheory.EllipticRank.QBar.Reduction
public import OAI.NumberTheory.RankCircuits.HX.WirePi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape
  FQ.Input.reg FQ.Input.many Performance.padWire Performance.rawWire

namespace Run
variable (z : Run)

lemma tap_pin {t : FQ.Input} {I : NSA.Obj.{0}} [t.G.Small I] {R S : t.sig.Wire}
    (f : I ⟶ᵢ t.Map R S)
    (split : ★[F := t.f, A := R.val, B := S.val](
      ∃ d : (I → B.Sig) →ₗ[F.g.𝕜] A.Sig,
        d.comp (LinearMap.pi f) = LinearMap.id))
    {H : HX t.G t.sig} {x : H.Pin ⊤ R} (h : ∀ i, H.act (f i) x = 0) : x = 0 := by
  obtain ⟨g,e⟩ : ∃ g : t.sig.Arr (Knobs.pi fun _ : I => S) R,
      g.comp (Knobs.tuple (W := fun _ => S) (fun i => f i)) = Knobs.id R := by
    obtain ⟨R,_⟩ := R; obtain ⟨S,b⟩ := S
    std_named [pw := t.packs (fun _ : I => ⟨S,b⟩)] with split
    rcases pw with ⟨_,rfl⟩
    simp
    exact split
  have : H.act (Knobs.tuple (W := fun _ => S) (fun i => f i)) x = 0 :=
    Pin.pi_ext (fun a => by rw [Pin.eval_act_tuple,h]; simp)
  rw [← H.act_id x,←e,HX.act_comp,this]; simp

lemma spool_pin {B : HX z.G z.feed.sig} {x : B.Pin ⊤ z.Sock}
    (h : ∀ a, B.act (z.spool a) x = 0) : x = 0 := by
  refine tap_pin (t := z.feed) (I := z.Path) (R := z.Sock) (S := z.String)
    (ℙᶠ(F.spool)) ?_ ?_
  · gstd; exact ⟨F.tape.symm.toLinearMap,LinearMap.ext (fun x => F.tape.symm_apply_apply x)⟩
  · intro a
    convert h a using 2
    gstd; rfl

variable {A : z.feed.sig.Wire}

/-- A read through which each nonzero-image spool factors.
Such a read is lossless, even on reduction (see `Tapped.dim`, `Tapped.red`). -/
def Tapped {B : HX z.G z.feed.sig} (U : B.Zone z.Sock) (f : z.Via z.Sock A) :=
  ∀ a, U.image (z.spool a) = ⊥ ∨ ∃ g : z.Via A z.String, z.spool a = g.comp f

variable {z} {f : z.Via z.Sock A}

lemma Tapped.dim {B : HX z.G z.feed.sig} {U : B.Zone z.Sock}
    (h : z.Tapped U f) : (U.image f).dim = U.dim := by
  refine Zone.dim_image_of_inj fun x hx e => z.spool_pin fun a => ?_
  rcases h a with l | ⟨g,r⟩
  · simpa only [l,Zone.mem_bot] using Zone.act_mem_image (z.spool a) hx
  · rw [r,HX.act_comp,e]; simp

variable {U : z.C.Zone z.Sock}

lemma Tapped.red (h : z.Tapped U f) (p) : z.Tapped (z.base.red₂ p U) f := by
  intro a
  rcases h a with l | r
  · left; refine eq_bot_iff.mpr ((z.base.Q.image_red_le p U _).trans ?_)
    rw [l,QBar.red_bot]
  · right; exact r

lemma Tapped.redImage (h : z.Tapped U f) (p) :
    z.base.red₂ p (U.image f) = (z.base.red₂ p U).image f := by
  refine (Zone.eq_of_le_of_dim_ge (z.base.Q.image_red_le ..) ?_).symm
  rw [(h.red p).dim,QBar.dim_red,QBar.dim_red,h.dim]

variable (z)

lemma tapped_pull (h : ∀ a, a ≠ z.here → U.image (z.spool a) = ⊥) :
    z.Tapped U z.pull := by
  intro a; by_cases eq : a = z.here
  · subst a; right; exact ⟨Knobs.id (K := z.feed.sig.toKnobs) _,by standardize; rfl⟩
  · left; exact h a eq

end Run

end OAI.NumberTheory.EllipticRank.Casting
