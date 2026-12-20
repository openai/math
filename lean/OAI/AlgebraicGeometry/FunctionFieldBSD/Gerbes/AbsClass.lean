module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.FrameKummer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.RawRoots

/-!
# Gerbes and absolute classes

`g.HasClass z x` says the strict gerbe g is an n-torsion cochain
representing x via exponentiation by z. The sign is chosen so Kummer
classes correspond to curvatures of twisted roots.
-/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry.Scheme.Gerb

open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge OAI.NumberTheory.Transcendence CategoryTheory Mu

open KummerRoot Et

variable {X Y : Scheme.{0}} {n : ℕ}

/-- g represents x. -/
def HasClass (g : X.Gerb) (z : On n X) (x : cohom (ZMod n) X 2) : Prop :=
  Carries (inc z) g x

lemma exists_hasClass (z : On n X) (x : cohom (ZMod n) X 2) :
    ∃ g : X.Gerb, g.HasClass z x :=
  Carries.exists_gerb _ _

lemma exists_class (g : X.Gerb) (z : On n X) (kill : g^n = 1) :
    ∃ x, g.HasClass z x :=
  trace2_rep z g kill

namespace HasClass

variable {g g' : X.Gerb} {z : On n X} {x x' : cohom (ZMod n) X 2}

lemma unique (h : g.HasClass z x) (h' : g.HasClass z x') : x = x' :=
  Carries.unique ((GerbBridge.ses z).inj _) h h'

lemma killed (h : g.HasClass z x) : g^n = 1 := by
  obtain ⟨c,-,-,e⟩ := h
  apply Subtype.ext
  change (g^n).unit = 1
  rw [map_pow, ← e, ← trace2_nsmul, killed_inc,trace2_zero]

lemma one : (1 : X.Gerb).HasClass z 0 :=
  Carries.one

lemma mul (h : g.HasClass z x) (h' : g'.HasClass z x') :
    (g*g').HasClass z (x+x') :=
  Carries.mul h h'

lemma inv (h : g.HasClass z x) : (g⁻¹).HasClass z (-x) :=
  Carries.inv h

lemma div (h : g.HasClass z x) (h' : g'.HasClass z x') :
    (g/g').HasClass z (x-x') :=
  Carries.div h h'

lemma pow (h : g.HasClass z x) (m : ℕ) :
    (g^m).HasClass z (m • x) :=
  Carries.pow h m

lemma zpow (h : g.HasClass z x) (m : ℤ) :
    (g^m).HasClass z (m • x) := by
  cases m with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa using (h.pow (n+1)).inv

lemma pull (h : g.HasClass z x) (f : Y ⟶ X) :
    (f.gerbMap g).HasClass (z.pull f) (pullH (ZMod n) f 2 x) :=
  Carries.pull h f _ (inc_pull z f)

lemma br_zero_iff (h : g.HasClass z x) :
    expU z 2 x = 0 ↔ ∃ T : X.TL, T.curv = g := by
  rw [← inc_H]
  exact Carries.br_zero_iff h

lemma of_curv (z : On n X) (L : X.Line) {T : X.TL} (h : T^n = X.tl L) :
    T.curv.HasClass z (z.c1 L) :=
  carries_curv z L h

lemma zero_iff (h : g.HasClass z x) :
    x = 0 ↔ ∃ T : X.TL, T.curv = g ∧ T^n = 1 := by
  constructor
  · rintro rfl
    obtain ⟨c,hc⟩ := Carries.of_zero h
    exact ⟨_,hc,killed_trace1 ..⟩
  · rintro ⟨T,rfl,t⟩
    obtain ⟨c,rfl⟩ := trace1_rep z T t
    exact h.unique (Carries.by_boundary _)

lemma c1_iff (h : g.HasClass z x) (L : X.Line) :
    x = z.c1 L ↔ ∃ T : X.TL, T.curv = g ∧ T^n = X.tl L := by
  constructor
  · intro e
    obtain ⟨T,t⟩ : ∃ T : X.TL, T^n = X.tl L := root1 z.invertible _
    obtain ⟨S,s,r⟩ := (h.div (of_curv z L t)).zero_iff.mp (sub_eq_zero.mpr e)
    exact ⟨S*T,by rw [map_mul,s,div_mul_cancel],by rw [mul_pow,r,t,one_mul]⟩
  · rintro ⟨T,rfl,t⟩
    exact h.unique (of_curv z L t)

lemma c1_iff_iso (h : g.HasClass z x) (L : X.Line) :
    x = z.c1 L ↔ ∃ T : X.TL, T.curv = g ∧ (T^n).Isomorphic (X.tl L) := by
  rw [h.c1_iff]
  constructor
  · rintro ⟨T,e,r⟩
    exact ⟨T,e,r ▸ TL.Isomorphic.refl _⟩
  · rintro ⟨T,e,u,r⟩
    obtain ⟨v,rfl⟩ := root0 z.invertible u
    exact ⟨X.prTL v * T, by rw [map_mul,e,curv_prTL,one_mul],
      by rw [mul_pow, ← map_pow, r, div_mul_cancel]⟩

end HasClass

end AlgebraicGeometry.Scheme.Gerb
