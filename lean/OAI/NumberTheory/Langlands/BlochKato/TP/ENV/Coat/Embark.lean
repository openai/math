module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Counter
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Authentic
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.HullUnary
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.PinWarp
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.PatchFinal

/-!
# Assembly up to movement existence

We can now make cushioned crew at any sufficiently large positive
constant, provided we can realize each individual priced move by
a compatible family related to tinted moves after peeking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV.Coat

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {O : Coat S T}
  {D : Finset (Place ℚ)}
  {x y : ℕ} {E : Seam K} {ax cx ay cy : ℝ}
  {m : ℕ} {r : Paint K}
  {g : Gleam p X (tack K)} {u : ℝ}

theorem cushioned (ctr : Counter S ρ g) (large : S.budget ≤ u) :
    ∃ (T : Staff X I) (O : Coat S T), O.c = u ∧ O.Cushioned ρ g := by
  choose Y p lic using fun x A C =>
    Warp.exists_licensed (ctr.leverP large x A C) (ctr.leverQ large x A C)
  let T₀ : Staff X I :=
    { patch := Y
      raise := fun _ _ _ _ _ => 0
      light := fun _ => 0
      bare := fun _ => 0
      move := fun _ _ _ _ _ _ _ _ => 0 }
  exact ⟨T₀, ⟨u,p⟩,rfl,⟨lic⟩⟩

theorem Cushioned.makeRaise (c : O.Cushioned ρ g) (ctr : Counter S ρ g)
    (x A C A' C') :
    ∃ f : (T.patch x A C).CoOp (T.patch x A' C') ∅ 0, S.Step A C A' C' →
      ∀ m, ((O.peek x A' C' m).putR (f.op m)).Matches (O.peek x A C m) := by
  by_cases s : S.Step A C A' C'
  · have inOK := (c.license x A C).toOK
    have outOK := (c.license x A' C').toOK
    obtain ⟨f,h⟩ := outOK.makeCo inOK.peek
      (fun m => (inOK.good m).nn) (c.exists_raise ctr x s)
    exact ⟨f,fun _ => h⟩
  · exact ⟨0,fun h => (s h).elim⟩

theorem Maneuver.pick (i : O.Maneuver ρ D) (x y E ax cx ay cy r) :
    ∃ f : (T.patch y ay cy).CoOp (T.patch x ax cx) {seam x y E} r,
      ∀ l h b, O.Price D x y E ax cx ay cy l h b r → ∀ m, O.Authentic ρ (f.op m) := by
  by_cases k : ∃ l h b, O.Price D x y E ax cx ay cy l h b r
  · obtain ⟨_,_,_,k⟩ := k
    obtain ⟨f,h⟩ := i k
    exact ⟨f,fun _ _ _ _ => h⟩
  · exact ⟨0,fun _ _ _ h => (k ⟨_,_,_,h⟩).elim⟩

theorem embark (ctr : Counter S ρ g) (large : S.budget ≤ u) (pos : 0 < u)
    (sail : ∀ {T : Staff X I} {O : Coat S T}, O.c = u → O.Cushioned ρ g → O.Maneuver ρ D) :
    ∃ (T : Staff X I) (O : Coat S T), O.c = u ∧ O.Cushioned ρ g ∧ O.Crew ρ D := by
  obtain ⟨T,O,rfl,c⟩ := cushioned ctr large
  have ok x A C := (c.license x A C).toOK
  choose a ha using c.makeRaise ctr
  choose l hl using fun x => (ok x 0 0).makeLight (fun m => (O.due_zero x m).le)
  choose b hb using fun x => (ok x 0 0).makeBare (fun m => (O.due_zero x m).le)
  choose f hf using (sail rfl c).pick
  let T' : Staff X I := ⟨T.patch, a,l,b,f⟩
  let O' : Coat S T' := ⟨O.c,O.probe⟩
  refine ⟨T',O',rfl,⟨c.license⟩,pos,ok,?_,hl,hb,?_⟩
  · intro x A C A' C'
    exact ha x A C A' C'
  · intro x y E ax cx ay cy lo hi s r k m d V hd hV
    exact hf x y E ax cx ay cy r lo hi s
      ⟨k.ne,k.sash,k.pos,k.eligible,k.oars,k.grants⟩ m hd hV

end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
