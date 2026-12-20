module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Type
public import OAI.NumberTheory.EllipticRank.LEX.Stamp
public import OAI.NumberTheory.RankCircuits.DeskTheory.Current
public import OAI.NumberTheory.RankCircuits.Flow.Motion

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α} {k l : Sector ι}

omit [NumberField K] in
lemma tap_vert (a : Chart S ι) (f : α → A) (d : ℝ) :
    tap (K := K) a f (d • coord none) = send d f := by
  rw [tap,here_vertical]

lemma solo_down (a : Chart S ι) (x : Station C α) (f : α → A)
    {d : ℝ} (hd : d ≤ 0) : solo x a f (d • coord none) = 0 := by
  rw [solo,tap_vert, ← x.ready.roll.cold_zero,
    ← zero_add (send ..)]
  exact x.ready.roll.record_free _ good_zero
    ((x.ready.anchor hd).mono fun _ h => (h.mono (fun _ _ => congrArg f)).add)

lemma Offer.down {e d : ℝ} (h : Knows b u a f (e • coord none)) (le : d ≤ e) :
    Knows b u a f (d • coord none) :=
  (h.copy _).weaken (by
    rw [← sub_smul d e (coord (ι := ι) none), solo_down _ _ _ (sub_nonpos.mpr le), add_zero])

open Flow (Test Read Ctx)
open scoped NumberField

/-- Passage from the raw angular calculus to pressure test prices. -/
lemma vertical {k : Kit C} (c : Ctx k.flow) (a : Chart S ι) (s : ℝ)
    (v : Option (FinPlace K)) (X Y : Exact c.Ω)
    (h : ∀ (b : Booth C c.Ω) (_ : b.x = (Kit.rig_ready c).box) (u : Config S K c.Ω),
      (∀ r ∈ Y, Knows b u a r.fn ((r.depth - s) • coord none)) →
      ∀ r ∈ X, Knows b u a r.fn ((r.depth - s) • coord none))
    (T : Test (ports S v) c.Ω) :
    c.Q v (fun _ => s) (widen (Y + X) + T) ≤ c.Q v (fun _ => s) (widen Y + T) := by
  let b : Booth C c.Ω := ⟨(Kit.rig_ready c).box,v,k.lab v,T.shift (-s)⟩
  let u := manifest S K (Y.shift (-s))
  have hk := h b rfl u (by
    rintro ⟨d,_|l,f⟩ m
    · unfold Knows
      rw [tap_vert]
      apply Offer.read
      apply manifest_holds
      unfold Test.shift
      rw [Test.mem_retime]
      exact ⟨.exact d f,m,rfl⟩
    · exact l.elim)
  have o : Offer b u (manifest S K (X.shift (-s))) 0 := by
    clear h
    induction X using test_cases with
    | zero => simpa using (@Offer.zero _ _ _ _ _ _ b u)
    | add X X' i j =>
      simp only [Test.add_shift,map_add]
      simp [or_imp, forall_and] at hk
      simpa using (i hk.1).add (j hk.2)
    | exact d f =>
      rw [Test.exact_shift,manifest_exact, ← tap_vert a]
      exact hk (.exact d f) (by simp)
    | probe _ l => exact l.elim
  have law := k.flow_laws
  have e (Z : Exact c.Ω) :
      c.Q v (fun _ => s) (widen Z + T) =
        b.q (manifest S K (Z.shift (-s))) - b.R.price (flavor v) 0 := by
    rw [← c.Q_shift _ _ _ (-s),Test.add_shift,Test.widen_shift,
      show (fun _ : c.I => s + -s) = (0 : c.I → ℝ) by ext; simp]
    exact b.pay_vertical (Z.shift (-s))
  rw [e,e,Test.add_shift,map_add]
  exact sub_le_sub_right (by simpa using o.cost (good_manifest _ _ _)) _

end OAI.NumberTheory.EllipticRank.ANG
