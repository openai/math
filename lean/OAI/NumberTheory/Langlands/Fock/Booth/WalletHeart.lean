module

public import OAI.NumberTheory.Langlands.Fock.Wallet
import OAI.NumberTheory.Langlands.BeltHeart

/-!
# Wallet from a boundary price and tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

variable {I : Type} {A B C S D T E R : TriCat.{0}} {P : Price A} {Q : Price B}

/-- Boundary price with log and ticket. -/
structure Booth (I : Type) {A : TriCat.{0}} (P : Price A) (C S : TriCat.{0}) where
  price : Price S
  ticket : Ticket I C.ac S.ac
  log : (A → ℝ) →ₗ[ℝ] (S → ℝ)

namespace Booth

@[instance_reducible]
def tab (b : Booth I P C S) : Ticket I C.ac (ch b.price) where
  tag X := b.ticket.tag (S.pack X.1)
  Ar i j F := b.ticket.Ar i j (S.packMor F.unheart)

@[instance_reducible]
def wallet (b : Booth I P C S) : Wallet I P C where
  cat := ch b.price
  ticket := b.tab
  length := rank b.price
  belt := meter b.price
  read := .comp
    { toFun := fun f X => f X.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    b.log

lemma valid (b : Booth I P C S) (t : b.ticket.Law) (q : QLinear (ch b.price))
    (r : ∀ {W k}, P.Reading W k → b.price.Reading (b.log W) k) :
    b.wallet.Valid where
  linear := q
  law := {
    tagged := fun X => t.tagged (S.pack X.1)
    id := fun i => t.id i
    ext := fun a c e => t.ext a c e
    seq := fun a c => t.seq a c
    iso := fun i j f => by
      obtain ⟨F,h⟩ := t.iso i j f
      exact ⟨.heart F.untri,h⟩
    roof := fun i j F => t.roof i j (S.packMor F.unheart) }
  belt_ok := b.price.belt_valid _
  tame := b.price.belt_tame _
  adds h := fun _ _ _ _ _ s => (r h).charge (Cuts.shortExact_iff.mp s).ext
  bound h X := (r h).bound X.1

lemma start (b : Booth I P A S) (G : AF A.ac S.ac)
    (d : P.Display b.price G.trio)
    (tags : ∃ t : ∀ x, b.ticket.tag (G x) (fun _ => x),
      ∀ {x y} (f : Mor x y), b.ticket.Ar (t x) (t y) (G.map f) (fun _ => f))
    (score : ∀ {W k}, P.Reading W k → ∀ X, b.log W (G.trio.obj X) = W X) :
    ∃ g, b.wallet.Starts g := by
  obtain ⟨t,h⟩ := tags
  have l := Lens.display d
  exact ⟨l.focus.atCenter,
    ⟨fun X => t (A.pack X.1), fun f => h (A.packMor f.unheart)⟩,
    l.focus.exact, l.focus.value_one, l.scales, fun r X => score r X.1⟩

lemma shows (b : Booth I P C S) (d : Booth I Q D T)
    (f : AF C.ac D.ac) (F : AF S.ac T.ac)
    (e : Focus b.price d.price F 1) (t : b.ticket.Un d.ticket f F) :
    ∃ g, b.wallet.Shows d.wallet f g :=
  ⟨e.atCenter,⟨⟨fun i => t.put i, fun a => t.map a⟩⟩,e.exact,e.value_one⟩

lemma mult (b : Booth I P C S) (d : Booth I Q D T) (e : Booth I Q E R)
    (a : BiAF A.ac B.ac B.ac) (f : BiAF C.ac D.ac E.ac) (F : BiAF S.ac T.ac R.ac)
    (r : Roll b.price d.price e.price F) (t : b.ticket.Bi d.ticket e.ticket f F)
    (s : ∀ {W k}, Q.Reading W k → P.ScalesRight a.trio W W →
      b.price.ScalesRight F.trio (d.log W) (e.log W)) :
    ∃ m, b.wallet.Mult d.wallet e.wallet a f m := by
  refine ⟨r.atCenter,
    ⟨⟨fun i j => t.put i j,fun i j => t.map i j⟩⟩,
    r.exact, r.value, r.scales, fun h g X Y => ?_⟩
  exact (s h g X.1 Y.1).trans
    (congrArg (· * d.log _ Y.1) (rank_re X).symm)

end Booth
end OAI.NumberTheory.Langlands.Fock
