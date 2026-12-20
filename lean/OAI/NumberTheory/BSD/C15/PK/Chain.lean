module

public import OAI.NumberTheory.BSD.C15.PK.Test
public import OAI.NumberTheory.BSD.C15.Pencil.Section
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI

/-!
# Cancelling a Weierstrass pencil

`Test.Kill.chain` for bracket chains in a mixed system. Cancelling the middle
pencil, on its own marker, needs enough width on this factor only.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Lit Mixed AC C15.PK

/-- Detection for a unary marker also with a spectator on disjoint variables. -/
class C15.PK.SpectatorAPI : Prop where
  exists_not_kill_pencil_join {X S} (F : Bank X S) {P q}
    (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    {s t r : Shape} (h : s.Join t r) {i w} (hy : s.Unary i w) (c : Weier)
    {u : ℚ} (hu : 0 < u) (hw : 30*u < w)
    {U} (hn : U ≠ ⊥) :
    ∃ j, ¬ (F.test P q r U).Kill (c.weight i) (c.pencil X.E i j) u

variable [SpectatorAPI] [TestAPI] [MarkAPI] [SupOrdAPI]
variable {X : Case} {S : ArithSys} {F : Bank X S}
variable {P : S.A.Point} {q : Option Nat.Primes}
variable {s t r : Shape} {i : Axis} {w u v : ℚ} {c : Weier} {m : ℕ}
variable {U : (P.obj (F.obj r)).DCut}
variable {a b : Width} {x y : Fin 2 → MarkVal}

namespace Mixed.Bank
export BSD.C15.PK.SpectatorAPI (exists_not_kill_pencil_join)

variable (F)

theorem cancel_pencil_pow
    (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    (h : s.Join t r) (hy : s.Unary i w) (c : Weier)
    (hm : 0 < m) (hw : 30*(m*u) < w)
    {f} (hf : (sectionsPK X.E t.z q).Sec a f)
    (hk : ∀ j, (F.test P q r U).Kill (a + m • c.weight i) (f * c.pencil X.E i j ^ m) u) :
    (F.test P q r U).Kill a f u := by
  have hu := (hk 0).pos
  have g := hf.mono h.z_right
  have e := g.step h.valid u
  rw [F.kill_iff_dmap hp e g hu]
  have ht := hf.step h.right u
  have h' := h.dec_right ht.width
  by_contra hn
  obtain ⟨j,he⟩ := F.exists_not_kill_pencil_join hp hq h' hy c
    (mul_pos (Nat.cast_pos.mpr hm) hu) hw hn
  have hb := c.pairPK X.E (h.z_left hy.mem) hq j
  exact he (((F.kill_mul_iff hp e g (hb.pow m) hu).mp (hk j)).root hb hm)

end Mixed.Bank

namespace C15.PK.Test.Kill

/-- Compose two bracket tests through the middle pencil. The outer pairs use
only markers complementary to the middle one; the width hypothesis on this
marker suffices. Also covers a powered (e.g. Frobenius) middle pencil. -/
theorem chain_pow
    (hk : (F.test P q r U).Kill (a + m • c.weight i)
      (bracket x (c.pencil X.E i ^ m)) u)
    (hl : (F.test P q r U).Kill (m • c.weight i + b)
      (bracket (c.pencil X.E i ^ m) y) v)
    (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    (h : s.Join t r) (hy : s.Unary i w)
    (hx : (sectionsPK X.E t.z q).Pair a x)
    (hz : (sectionsPK X.E t.z q).Pair b y)
    (hm : 0 < m) (hw : 30*(m*(u+v)) < w) :
    (F.test P q r U).Kill (a+b) (bracket x y) (u+v) :=
  F.cancel_pencil_pow hp hq h hy c hm hw (hx.bracket hz)
    (hk.triangle hl (hx.mono h.z_right) (hz.mono h.z_right))

theorem chain
    (hk : (F.test P q r U).Kill (a + c.weight i)
      (bracket x (c.pencil X.E i)) u)
    (hl : (F.test P q r U).Kill (c.weight i + b)
      (bracket (c.pencil X.E i) y) v)
    (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    (h : s.Join t r) (hy : s.Unary i w)
    (hx : (sectionsPK X.E t.z q).Pair a x)
    (hz : (sectionsPK X.E t.z q).Pair b y)
    (hw : 30*(u+v) < w) :
    (F.test P q r U).Kill (a+b) (bracket x y) (u+v) :=
  chain_pow (c := c) (by simpa using hk) (by simpa using hl)
    hp hq h hy hx hz (Nat.zero_lt_one) (by simpa using hw)

end C15.PK.Test.Kill

end OAI.NumberTheory.BSD
