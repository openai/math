module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Yoke
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rime
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Drives.Chrome

/-!
# Marked sampling
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Yoke

open LatticeModifications PIT Lab _root_.CategoryTheory DG _root_.Filter Wall Teller Venue Tyrol

-- Avoid projection unfolding for sampled venue categories
set_option backward.isDefEq.lazyProjDelta false

variable {I J D E σ : Type} [AddCommGroup D] [AddCommGroup E] [Finite σ]
  {S : I → Type} {M N : Machine J} {p : ∀ i, S i → J} {U : UFrame I}
  {R : Roster} {W : Wall.Shape R} {Q : Counter W σ}
  {s : Sleigh U M p D σ} {t : Sleigh U N p E Q.ι}
open Chord Collapse

namespace Ready

variable {y : Yoke Q s t}

private lemma ext {G H : Graph} {p q : ∀ {i j}, G.edge i j → Prop}
    {ok : G.Obj → Prop} {x : ∀ i, ok i → H.Obj}
    {f : ∀ {i j} (e : G.edge i j), p e → ∀ a b, H.edge (x i a) (x j b)}
    {g : ∀ {i j} (e : G.edge i j), q e → ∀ a b, H.edge (x i a) (x j b)}
    (a : ∀ {i j} (e : G.edge i j), p e = q e) :
    (∀ {i j} (e : G.edge i j) h k b c, f e h b c = g e k b c) →
    (Graph.Dap.mk (G := G) (H := H) ok p x f) = Graph.Dap.mk ok q x g := by
  obtain rfl : @p = @q := by funext _ _ e; exact a e
  intro he
  congr 1
  funext _ _ e h b c
  exact he e h h b c

omit [Finite σ] in
private lemma yaw (i : I) : t.lift i = Rime.yaw (t.clip.clip i) t.eff := by
  unfold lift Clippings.lift Rime.yaw
  apply ext
  · intro _ _ e; cases e <;> rfl
  · intro _ _ e; cases e <;> intros <;> rfl

private lemma filled {d : Q.E} (e : ∀ d, t.eff (y.bill d))
    {i a} (h : (y.rim i).Strong d a) :
    Drives (y.rim i).paid (turnbill y.bill e d) (t.fill Q.footing.cone i) (Q.dir.desk.v d) a :=
  let ⟨_,S,r,c,j⟩ := h
  ⟨S,r,by unfold Sleigh.fill; rw [yaw]; exact Rime.fill (t.clip.clip i) c,j⟩

variable [CanvasLaw] [CastLaw] [BookLaw] [U.CI] [Price.InitialAPI]
  {n : ℕ} (h : y.Ready n) {d : Q.E}
  {b : ∀ i, Mark (y.rim i).paid.C} (k : ∀ᶠ i in U.f, (y.rim i).Strong d (b i))
include h k

private lemma trace (e : ∀ d, t.eff (y.bill d)) :
    let B := t.family Q.footing.cone
    ∃ c, Drives B.book (turnbill y.bill e d)
        (y.cut.booth.gen.post (t.float Q.footing.cone).h) (Q.dir.desk.v d) c ∧
      Mark.Trace B.bup b c := by
  intro B
  exact Drives.mix B h.crew.stock h.paid.issues (k.mono fun _ x => filled e x)

variable [PlayLaw]

lemma backs :
    ∃ c, Mark.Trace (t.family Q.footing.cone).bup b c ∧
      ∀ a, y.cut.booth.Strong d a → a.BacksMap c (t.float Q.footing.cone) := by
  obtain ⟨_,e,_⟩ := k.exists
  obtain ⟨c,r,j⟩ := h.trace k e
  refine ⟨c,j,?_⟩
  have m := h.crew.stock.inPrint
  rintro a ⟨_,z⟩
  exact z.backs h.cropped.on_.polished.valid (Route.enters_id _) h.paid.toPassport
    (fun _ hz => Seal.Mode.complete _ (m.complete hz)) m.bench r

omit k

lemma sample : y.cut.booth.Sample U y.rim y.ride :=
  ⟨h.fare,_,h.paid.toPassport,h.check,fun _ _ j => h.backs j⟩

/-- To pay at a wide sample, it suffices to commute the discount square. -/
lemma spray {A : Venue (orthant σ)} {P : I → Venue (orthant σ)}
    (f : y.hub.bare.C ⟶ A.C) (g : ∀ i, (y.rim i).bare.C ⟶ (P i).C)
    {a : A.C ⟶ (mix U P).C}
    (e : s.scan (orthant σ) ≫ mixMap U (fun i => (y.rim i).bare) P g = f ≫ a) :
    Stall.Spray ⟨y.hub,f⟩ U (fun i => ⟨y.rim i,g i⟩) a := by
  right
  refine ⟨_,_,_,⟨_,h.cropped⟩,y.cut.isIso h.valid h.bare.dense,y.cut.gate h.valid,h.sample,?_⟩
  exact (congrArg (y.cut.ramp ≫ ·) e.symm).trans (Category.assoc ..).symm

end Ready
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Yoke
