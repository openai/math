module
public import OAI.NumberTheory.EllipticRank.Low.AutoCore
public import OAI.NumberTheory.EllipticRank.Low.Smooth

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

namespace Tune
attribute [relay] fix0 fix1 fix2 fix3 Fix.add Fix.sub Fix.mul Fix.max Fix.min
    Fix.half fix_res Fix.times Span.add Span.sub zero
end Tune
namespace Portal
attribute [relay] prod top bot dim id zero fst snd
attribute [relay] Gentle.roll Gentle.back Gentle.obj Gentle.quo
namespace Matches
attribute [relay] obj quo dim prod inf sup inc proj
end Matches
namespace Maps
attribute [relay] comp add neg sub preimage image ker range graph
  pair copair prod subMap quoMap
end Maps
end Portal
namespace Render
attribute [relay] V V₂ Vy Y₂ Y Lens
  gentle_V₂ gentle_Vy gentle_Y₂ gentle_Y gentle_Lens
  tray film cost double
  vx vy vy₂ ev br res rad ey resY radY fly ey₂
  ver₂ res₂ pour lo hi focus beam cut arc slice
end Render

namespace Rules

variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y Z : C.Obj} {x y z : D.Obj}
variable {t : Tune G L}

variable {a : Portal t X x} {b : Portal t Y y} {c : Portal t Z z}
variable {F : X ⟶ₕ Y} {f : x ⟶ₕ y} {U U' : X.Sub} {u u' : x.Sub}
variable {V : Y.Sub} {v : y.Sub}

@[relay] theorem and {A B P Q} (h : Sends t A P) (k : Sends t B Q) :
    Sends t (A ∧ B) (P ∧ Q) := fun p => ⟨h p.1,k p.2⟩

@[relay] theorem sub_eq (h : a.Matches U u) (k : a.Matches U' u') :
    Sends t (U = U') (u = u') := h.eq k
@[relay] theorem sub_le (h : a.Matches U u) (k : a.Matches U' u') :
    Sends t (U ≤ U') (u ≤ u') := h.le k

@[relay] theorem map_eq {H g} (h : a.Maps b F f) (k : a.Maps b H g) :
    Sends t (F = H) (f = g) := h.eq k

@[relay] theorem span_eq {A B m n} (h : t.Span A m) (k : t.Span B n) :
    Sends t (A = B) (m = n) := h.eq k
@[relay] theorem span_le {A B m n} (h : t.Span A m) (k : t.Span B n) :
    Sends t (A ≤ B) (m ≤ n) := h.le k

@[relay] theorem mono (h : a.Maps b F f) : Sends t F.Injective f.Injective := h.mono
@[relay] theorem epi (h : a.Maps b F f) : Sends t F.Surjective f.Surjective := h.epi
@[relay] theorem bij (h : a.Maps b F f) : Sends t F.Bijective f.Bijective := h.bij

@[relay] theorem mounts {W w} {d : Portal t W w}
    {H : Z ⟶ₕ W} {g : z ⟶ₕ w}
    {P : U.obj ⟶ₕ Z} {p : u.obj ⟶ₕ z}
    {Q : V.obj ⟶ₕ W} {q : v.obj ⟶ₕ w}
    (hU : a.Matches U u) (hV : b.Matches V v)
    (h : a.Maps b F f) (k : c.Maps d H g)
    (l : hU.obj.Maps c P p) (r : hV.obj.Maps d Q q) :
    Sends t (Mounts F H P Q) (Mounts f g p q) := by
  rintro ⟨s,e⟩
  exact ⟨(h.image hU).le hV s,
    (r.comp (h.subMap hU hV s _)).eq (k.comp l) e⟩

@[relay] theorem free [C.Rolls] [D.Rolls] (h : a.Gentle) (k : a.Matches U u)
    {B s M m} (d : t.Fix B s) (n : t.Span M m) :
    Sends t (U.Free B M) (u.Free s m) :=
  h.free k d n

end Rules

namespace Render

variable {z : Plates false} {r : Scope z.toParams} {b : KitParts r.drop}
variable (f : Render z r b)

@[relay 1100] theorem unit_mul {A x} (h : f.tune.Fix A x) :
    f.tune.Span (z.unit * A) (b.out.unit * x) := by
  unfold Tune.Span
  rw [← f.unit, mul_comm _ A, mul_div_cancel_right₀ _ f.tune.pos.ne', f.one, one_mul]
  exact h

@[relay] theorem fix_B : f.tune.Fix z.B b.out.B := by
  refine f.tune.fix_res ?_
  rtrop [r.bigger]

@[relay] theorem middle (x p) {U u} (h : (f.V x).Matches U u) :
    (f.Vy x p).Matches (z.onMiddle p U) (b.out.onMiddle p u) := by
  relates

end Render
