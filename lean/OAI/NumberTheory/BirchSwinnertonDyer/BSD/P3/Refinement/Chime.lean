module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Dia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.PP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Relay

/-!
Finite pp-presentation of Laurent entries from ordinary gate tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge MeasureTheory
  Belfry BSDSpec.Timepiece.Comb Cast Category

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
local notation "A" => M.drama n

variable {I : Type} [Fintype I] [LinearOrder I]
  (B : Block z I) (w : I → Wet R p) (i : I)

private def monoShow {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] : Relay Unit C D where
  obj x := F.obj (x ())
  map f := F.map (f ())
  add _ _ := F.map_add
  id _ := F.map_id _
  comp _ _ := F.map_comp ..

private lemma commute_lens {C D : Type*} [Category* C] [Category* D] {W X : C}
    (F : C ⥤ D)
    {θ : End (F.obj W)} {u : F.obj X ⟶ F.obj X} {f : X ⟶ X} {s : W ⟶ X} {r : X ⟶ W}
    (hs : F.map s ≫ u = θ ≫ F.map s) (hr : F.map r ≫ θ = u ≫ F.map r) (hf : F.map f ≫ u = u ≫ F.map f) :
    Commute θ (F.map (s ≫ f ≫ r)) := by
  change _ ≫ θ = θ ≫ _
  rw [F.map_comp,F.map_comp,assoc,assoc,hr, ← assoc _ u, hf,assoc,← assoc,hs,assoc]

lemma rays_pp [Nontrivial I] (a) (k j) :
    PP ((A).tests B) ((M.rays n B w i a).entry k j) := by
  obtain ⟨F,θ,_,htest,r⟩ := PP.universal ((A).tests B)
  apply r
  obtain ⟨η,base,ok⟩ := ring_dia M n B F θ htest
  let U : (monoShow F).Mix (fun _ => (A).production B w)
      (fun _ => (A).production B w) θ.coeHom :=
    ⟨(fun x => η.app (State.mount w x)),
     fun f => η.naturality (homOfLE (State.mount_mono w f)), by
      have e : F.map ((A).arr B (State.mount_lull w).ge) ≫ η.app _ =
          η.app _ ≫ F.map ((A).arr B (State.mount_lull w).ge) := η.naturality (homOfLE (State.mount_lull w).ge)
      change F.map (((A).pass B).hom ≫ (A).arr B (State.mount_lull w).ge) ≫ η.app _ =
        θ ≫ F.map (((A).pass B).hom ≫ (A).arr B (State.mount_lull w).ge)
      erw [F.map_comp,assoc,e,← assoc,← base,assoc]⟩
  let s := both j k
  let t := State.canvas w s
  have es : F.map ((A).send B w s j) ≫ η.app t = θ ≫ F.map ((A).send B w s j) := U.send s j
  have er : F.map ((A).read B w s k) ≫ θ = η.app t ≫ F.map ((A).read B w s k) := U.read s k
  exact commute_lens F es er (ok i a t (M.ψ_live n B (State.canvas_live ..)))

lemma beam_origin (a) (k j : Unit → ℤ) :
    ∃ r s, (M.beam n (B.k i) (w i) a).entry k j = (M.rays n B w i a).entry r s := by
  let p (x : Unit → ℤ) (t : I) := if t = i then x () else 0
  refine ⟨p k, p j, ?_⟩
  have g x : p x ∘ oneRole i = x := funext fun _ => ite_eq_left rfl
  rw [M.rays_axis, Calculus.onAxes_entry, g, g, ite_eq_left]
  intro t h
  have : t ≠ i := fun e => h ⟨(),e.symm⟩
  simp [p,this]

lemma beam_pp [Nontrivial I] (u : Wet R p) (a) (k j) :
    PP ((A).tests B) ((M.beam n (B.k i) u a).entry k j) := by
  obtain ⟨r,s,e⟩ := M.beam_origin n B (fun _ => u) i a k j
  rw [e]
  exact M.rays_pp n B (fun _ => u) i a r s

lemma beam_support {x y : Axis z} (ne : x ≠ y) (u : Wet R p) (a) (k j) :
    (M.beam n x u a).entry k j ∈ (A).support {x, y} := by
  let D : Block z Bool :=
    ⟨⟨fun b => if b then x else y, by
        rintro (_|_) (_|_) e
        · rfl
        · exact (ne e.symm).elim
        · exact (ne e).elim
        · rfl⟩, {x,y}, by rintro (_|_) <;> simp⟩
  intro θ h
  have k := ((A).shows_iff D θ).mp (h D le_rfl)
  exact (M.beam_pp n D true u a _ _).commute θ k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
