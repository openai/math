module

public import OAI.NumberTheory.Langlands.Fock.Lobby
public import OAI.NumberTheory.Langlands.Fock.Ticket

/-!
# Wallet of readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

variable {A B C : TriCat.{0}}

/-- At a category on a net: a boundary category, with coordinate tickets,
and extension of readings from the origin price. -/
structure Wallet (I : Type) (P : Price A) (C : TriCat.{0}) where
  cat : Ac.{0}
  [abel : Abel cat]
  ticket : Ticket I C.ac cat
  length : Length cat ℝ
  belt : Belt cat
  read : (A → ℝ) →ₗ[ℝ] (cat → ℝ)

attribute [instance] Wallet.abel

namespace Wallet

variable {I : Type} {D E : TriCat.{0}} {P : Price A} {Q : Price B}

structure Valid (x : Wallet I P C) : Prop where
  linear : QLinear x.cat
  law : x.ticket.Law
  belt_ok : x.belt.Valid x.length
  tame : x.belt.Tame
  adds {W k} : P.Reading W k → Adds (x.read W)
  bound {W k} : P.Reading W k → ∀ X, |x.read W X| ≤ k * x.belt.mass X

/-- Diagonal embedding. -/
structure Starts (x : Wallet I P A) (d : AF (ch P) x.cat) : Prop where
  tag : ∃ t : ∀ X, x.ticket.tag (d X) (fun _ => A.pack X.1),
    ∀ {X Y} (f : Mor X Y), x.ticket.Ar (t X) (t Y) (d.map f)
      (fun _ => A.packMor f.unheart)
  exact : d.Exact
  value (X) : x.length (d X) = rank P X
  scales : (meter P).Scales x.belt d 1
  score {W k} : P.Reading W k → ∀ X, x.read W (d X) = W X.1

/-- Boundary projection. -/
structure Shows (x : Wallet I P C) (y : Wallet I Q D)
    (f : AF C.ac D.ac) (g : AF x.cat y.cat) : Prop where
  tag : Nonempty (x.ticket.Un y.ticket f g)
  exact : g.Exact
  value (X) : y.length (g X) = x.length X

/-- Boundary product over passive. -/
structure Mult (x : Wallet I P C) (y : Wallet I Q D) (z : Wallet I Q E)
    (a : BiAF A.ac B.ac B.ac) (b : BiAF C.ac D.ac E.ac)
    (m : BiAF x.cat y.cat z.cat) : Prop where
  tag : Nonempty (x.ticket.Bi y.ticket z.ticket b m)
  exact : m.Exact
  value (X Y) : z.length (m X Y) = x.length X * y.length Y
  scales (X) : y.belt.Scales z.belt (m.left X) (x.length X)
  score {W k} : Q.Reading W k → P.ScalesRight a.trio W W →
    ∀ X Y, z.read W (m X Y) = x.length X * y.read W Y

/-- Multiply constant inputs. -/
lemma triangle {x : Wallet I P A} {y : Wallet I Q B} (hy : y.Valid)
    {F : AF (ch P) x.cat} (f : x.Starts F)
    {G : AF (ch Q) y.cat} (g : y.Starts G)
    {a} (r : Roll P Q Q a) {m} (t : x.Mult y y a a m) :
    Nonempty (BiAI (m.pre F G) (r.atCenter.post G)) := by
  obtain ⟨tx,u⟩ := f.tag
  obtain ⟨ty,v⟩ := g.tag
  obtain ⟨k⟩ := t.tag
  choose e h using fun X Y =>
    hy.law.iso (k.put (tx X) (ty Y)) (ty (r.atCenter X Y)) (fun _ => .refl _)
  refine ⟨⟨e, ?_⟩⟩
  intro X X' Y Y' i j
  let arrow := a.map (A.packMor i.unheart) (B.packMor j.unheart)
  exact hy.law.ext
    (hy.law.seq (k.map (u i) (v j)) (h _ _))
    (hy.law.seq (h X Y) (v (r.atCenter.map i j)))
    (fun _ => (Mor.seq_aid arrow).trans (Mor.aid_seq arrow).symm)

end Wallet
end OAI.NumberTheory.Langlands.Fock
