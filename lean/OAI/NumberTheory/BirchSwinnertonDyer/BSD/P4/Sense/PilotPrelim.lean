module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PilotSplit

/-!
# Preliminary transport

On a piece of fixed color we can act by that matrix: strip the source
word (paying an extra fee at the source), take linear combinations,
and use the effective columns at the target. This `Display` is built
even on a fixed edge slot without restricting. Put the pieces together
using the fee projectors.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps : List (Cut (STw p I))} {x y : Wrd I}
variable {d e c : STw p I}

lemma display_rightMat (bg : Option (Wrd I))
    (M : Matrix y.ι x.ι (ZMod (p.val ^ S.n)))
    (hx : ∀ k, ∃ f : Sat (S.slot (x.onRight bg) ps) (S.slot (bg.getD 1) ps) d,
      S.Display f (x.take bg _ k))
    (hy : ∀ i, ∃ f : Sat (S.slot (bg.getD 1) ps) (S.slot (y.onRight bg) ps) e,
      S.Display f (y.put bg _ i))
    (hc : d+e ≤ c) (hn : 0 ≤ c) :
    ∃ f : Sat (S.slot (x.onRight bg) ps) (S.slot (y.onRight bg) ps) c,
      S.Display f (WW.rightMat x y bg M) := by
  choose a ha using hx
  choose b hb using hy
  have hl : STw.Lit c := .of_nonneg hn
  have lift (i k) := ZMod.intCast_surjective (M i k)
  choose m hm using lift
  have he : WW.rightMat x y bg M =
      ∑ i : y.ι, ∑ k : x.ι, m i k • (y.put bg _ i * x.take bg _ k) := by
    ext u v
    obtain ⟨⟨i,j⟩,rfl⟩ := (y.pairRight bg).surjective u
    obtain ⟨⟨k,l⟩,rfl⟩ := (x.pairRight bg).surjective v
    simp [Matrix.sum_apply, Matrix.mul_apply, zsmul_eq_mul, ite_and, hm]
  rw [he]
  exact ⟨_,Display.sum _ (fun i _ => Display.sum _ (fun k _ =>
    (((ha k).comp (hb i)).relax hc).zsmul (m i k)) hl) hl⟩

lemma splice_display
    {α κ : Type*} [Finite κ] [DecidableEq κ]
    (M : κ → Matrix y.ι x.ι (ZMod (p.val ^ S.n)))
    (hM : ∀ i, ∃ f : Sat (S.slot x ps) (S.slot y ps) d, S.Display f (M i))
    (slot : α → List (Cut (STw p I))) (test : α → κ → Prop) (he : 0 ≤ e)
    (hp : ∀ i, ∃ f : Sat (S.slot y ps) (S.slot y ps) e,
      ∀ t j, test t j → ∀ h : S.Restr ps (slot t),
        f.descend (h y) (h y) = if i = j then (Sat.id _).relax he else 0)
    (hle : d+e ≤ c) :
    ∃ f : Sat (S.slot x ps) (S.slot y ps) c,
      ∀ t i, test t i → ∀ h : S.Restr ps (slot t),
        S.Display (f.descend (h x) (h y)) (M i) := by
  choose a ha using hM
  choose b hb using hp
  let := Fintype.ofFinite κ
  refine ⟨(∑ i, (a i).comp (b i)).relax hle, fun t i hi h => ?_⟩
  rw [Sat.descend_relax, Sat.descend_sum, Finset.sum_eq_single i]
  · rw [Sat.descend_comp _ _ _ (h y), hb _ t i hi h, ite_eq_left rfl]
    have hh := ((ha i).descend h).comp (.relax .id he)
    rw [Matrix.one_mul] at hh
    exact hh.relax hle
  · intro j _ hne
    rw [Sat.descend_comp _ _ _ (h y), hb _ t i hi h, ite_eq_right hne, Sat.comp_zero]
  · simp

lemma pilot_prelim (r : Crossing I) (bg : Option (Wrd I)) {E : Cut Seam}
    {P Q : Cut Pole} (hc : E.val.Compact) (hw : r.A.Elastic p)
    (hp : SharpPays p r.A.coeff E.val P.val Q.val) :
    ∃ (m n : ℕ), ∃ f : S.Crew r bg E
      (SBase.ordPin p r.x P + SBase.ordPin p r.y Q + m • S.unet.c r.x + n • S.unet.c r.src), Pilots f := by
  classical
  obtain ⟨m,hm⟩ := S.select r hc hp (r.Y.onRight bg)
  obtain ⟨n,hn⟩ := (S.unary_basis _ _ (r.A.hull r.src r.cs)).clear
  let a := S.net.cost (Pi.single r.src n)
  let b := STw.ordPin p r.x P + STw.ordPin p r.y Q + m • S.net.c r.x
  let u := SBase.ordPin p r.x P + SBase.ordPin p r.y Q + m • S.unet.c r.x + n • S.unet.c r.src
  have le : a.val + b.val ≤ (STw.plainCut u).val := by
    suffices STw.plainCut u = a + b by rw [this]; exact le_rfl
    rw [add_comm a]
    unfold u a b
    rw [map_add,map_add,map_add,map_nsmul,map_nsmul,Patch.Net.cost_single]
    rfl
  let ps := r.seam p E
  have lift (M : r.Colors p S.n) :
      ∃ f : Sat (S.slot (r.X.onRight bg) ps) (S.slot (r.Y.onRight bg) ps) a.val,
        S.Display f (WW.rightMat r.X r.Y bg M) :=
    S.display_rightMat (x := r.X) (y := r.Y) (ps := ps) bg M
      (fun k => ⟨_,(S.displayX_addOn_out r.X bg _ hn k).qslot⟩)
      (fun i => ⟨_,S.display_sail bg ps r.A r.dest r.cd hw i⟩) (add_zero _).le a.2
  obtain ⟨f,hf⟩ := S.splice_display _ lift (r.seam p)
    (fun D M => D ≤ E ∧ r.Solid D M) b.2 (fun M =>
      let ⟨g,hg⟩ := hm M
      ⟨g,fun D N h _ => hg D h.1 N h.2⟩) le
  exact ⟨m,n,f,fun D h M hM => hf D M ⟨h,hM⟩ (S.restr_seam r h)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
