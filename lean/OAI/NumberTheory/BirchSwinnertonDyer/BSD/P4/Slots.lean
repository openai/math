module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Recall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Division on the quotient slot
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

lemma Wide.SES.right_iso_of_back {A B D A' B' D' : C}
    {i : A ⟶ B} {p : B ⟶ D} {j : A' ⟶ B'} {q : B' ⟶ D'}
    (h : SES i p) (k : SES j q)
    (g : B ⟶ B') (u : D ⟶ D')
    [IsIso g] (back : j ≫ inv g ≫ p = 0) (right : p ≫ u = g ≫ q) :
    IsIso u := by
  obtain ⟨z,e⟩ := k.cokernel (inv g ≫ p) back
  have := h.epi
  have := k.epi
  refine ⟨z,?_,?_⟩
  · rw [← cancel_epi p, ← Category.assoc,right, Category.assoc,e,
        IsIso.hom_inv_id_assoc,Category.comp_id]
  · rw [← cancel_epi q, ← Category.assoc,e, Category.assoc,right,
        IsIso.inv_hom_id_assoc,Category.comp_id]

open Depth DSeq BSD.P3.Vol
variable [CostCat C]


section
variable {I : Type} [Fintype I]

private lemma sigma_prop (X : I → DSeq C) :
    ∑ i, (PActs.σπ X i).arrow ≫ (PActs.σι X i).arrow = 𝟙 _ := by
  apply MatSystem.hom_ext
  rw [MatSystem.mat_sum]
  have := congrArg Hom.mat (sigma_total X)
  rw [mat_sum] at this
  exact this

private lemma sigma_iso {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i}
    (p : ∀ i, PActs (f i)) (s : PActs (sigmaMap f))
    (iso : ∀ i, IsIso (p i).arrow) : IsIso s.arrow := by
  refine ⟨∑ i, (PActs.σπ Y i).arrow ≫ inv (p i).arrow ≫ (PActs.σι X i).arrow, ?_,?_⟩
  · rw [Preadditive.comp_sum, ← sigma_prop]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : s.arrow ≫ (PActs.σπ Y i).arrow = (PActs.σπ X i).arrow ≫ (p i).arrow :=
      ofLiteralEq (map_σπ ..)
    rw [← Category.assoc,e,Category.assoc,IsIso.hom_inv_id_assoc]
  · rw [Preadditive.sum_comp, ← sigma_prop]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (PActs.σι X i).arrow ≫ s.arrow = (p i).arrow ≫ (PActs.σι Y i).arrow :=
      ofLiteralEq (σι_map ..)
    rw [Category.assoc,Category.assoc,e,IsIso.inv_hom_id_assoc]

private lemma sigma_precision {J : Type} {u w : J → ℝ} {X : I → DSeq C} {Z : DSeq C}
    {f g : J → (Z.prop ⟶ (sigma X).prop)}
    (h : ∀ i, Approximates u w (fun j => f j ≫ (PActs.σπ X i).arrow)
      (fun j => g j ≫ (PActs.σπ X i).arrow)) :
    Approximates u w f g := by
  have := Approximates.sum fun i => (h i).post (.const _ (PActs.σι X i).arrow)
  simpa only [Category.assoc, ← Preadditive.comp_sum, sigma_prop, Category.comp_id] using this

end


namespace Laurent.Model

variable {h : V → ℝ} {X : Wide V C} {b : X.Coords} {s : Finset V} {a : Pole V}

abbrev Clean (h : V → ℝ) (M : Model b s a) :=
  Tame (tameSys C) h 0 (fun _ : Unit => M)

namespace Clean
variable {M : Model b s a} (p : Clean h M)
omit [Nontrivial V]
include p

lemma inclP : PActs M.incl := p.incl.pacts () M.incl_drop
lemma projP : PActs M.proj := p.proj.pacts () M.proj_drop
lemma retP : PActs M.ret := p.ret.pacts () M.ret_drop
lemma secP : PActs M.sec := p.sec.pacts () M.sec_drop

lemma ses : SES p.inclP.arrow p.projP.arrow :=
  Splits.ses ⟨p.retP.arrow, p.secP.arrow, ofLiteralEq M.splitting.zero,
    ofLiteralEq M.splitting.i_r, ofLiteralEq M.splitting.s_p,
    ofLiteralEq M.splitting.total⟩

lemma embedP {b} (hb : X.High b) (g : Covers s a b) :
    PActs (M.embed hb g) := by
  obtain ⟨k,d⟩ := (M.embed hb g).literal.fwd 0
  apply (p.embed (.const ..) (fun _ => hb) (fun _ => g)).pacts () (d := -(k:ℝ))
  intro y x e
  simpa using d e le_rfl


lemma detect {Z : PropCat C} {f g : M.Γ.prop ⟶ Z}
    (e : ∀ {b} (hb : X.High b) (k : Covers s a b),
      (p.embedP hb k).arrow ≫ f = (p.embedP hb k).arrow ≫ g) :
    f = g := by
  apply PropCat.ιCore_ext
  intro i
  have gen : PActs (coreMap (M.gen i)) :=
    (p.coreMap_gen (fun _ => i) (.const ..)).pacts () (coreMap_drop _)
  have ge : gen.arrow ≫ (p.embedP (M.genHigh i) (M.genCovers i)).arrow =
      (PActs.ιCore _ i).arrow := ofLiteralEq (M.gen_embed i)
  rw [← ge,Category.assoc,Category.assoc,e]

end Clean
end Laurent.Model

namespace XTide

open Laurent

variable {h : V → ℝ} {c : ℝ} {X : XTide v C} {D : Playback X}
  {s : Finset V} {a : Pole V} {q r : ℝ}
  {M : Model (D.atQ q) s a} {N : Model (D.atQ r) s a}


namespace Playback.Nice

variable (m : Playback.Nice h D) (p : Model.Clean h M) (t : Model.Clean h N)
include m

lemma system (e : q ≤ r) (s : Finset V) :
    PActs ((X.inc e).LA (D.atQ q) (D.atQ r) s) :=
  ((m.tame.inc (.const _ q) (.const _ r) fun _ => e).LA
    (m.coord (.const ..)) (m.coord (.const ..)) (.const ..)
    (.one ..) (fun _ => X.fits _)).pacts () (.sigmaMap (fun _ => D.α_drop ..))

include p t

lemma quotientP (e : q ≤ r) : PActs (M.actY N (X.inc e)) :=
  p.secP.comp ((m.system e s).comp t.projP)

end Playback.Nice

namespace Full

variable (d : Full h c X) (m : Playback.Nice h D) (hs : v ∈ s)
  (p : Model.Clean h M) (t : Model.Clean h N) (e : q ≤ r)

abbrev π (X : XTide v C) (q : ℝ) (s : Finset V) (w : s) :=
  (PActs.σπ ((X.X q).areas s) w).arrow

abbrev full {b} (hb : (X.X q).High b) (k : Covers s a b) :=
  (p.embedP hb k).arrow ≫ p.inclP.arrow

lemma full_proj {b} (hb : (X.X q).High b) (k : Covers s a b) (w : s) :
    full p hb k ≫ π X q s w = m.openAt w hb :=
  ofLiteralEq ((congrArg (· ≫ DSeq.σπ _ w) (M.embed_incl hb k)).trans
    (Coords.expandAll_σπ ..))

lemma back_proj (w : s) [IsIso (m.step e w)] [IsIso (m.system e s).arrow] :
    inv (m.system e s).arrow ≫ π X q s w = π X r s w ≫ inv (m.step e w) := by
  have eq : (m.system e s).arrow ≫ π X r s w = π X q s w ≫ m.step e w :=
    ofLiteralEq (Hom.LA_σπ ..)
  rw [IsIso.inv_comp_eq, ← Category.assoc, eq, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]

include d

/-- At each precision represent backward action on an expansion by
first dividing the section, then re-expanding. -/
lemma replay {b} (hb : (X.X r).High b) (w : V) {g}
    (hg : m.step e w ≫ g = 𝟙 _) :
    let page := Span.castOut X q r hb
    Approximates (fun n : ℕ => ell n) (fun n => fee c r n)
      (fun _ => m.openAt w hb ≫ g)
      (fun n => d.pull e (page n) ≫ m.openAt w (page n).hi) := by
  have p : Round h c (fun _ : Unit => 0) (fun _ => D) (fun _ => q) (fun _ => r) :=
    ⟨d,m,.const ..,.const ..,fun _ => e⟩
  have t := p.test (w := fun n : ℕ => ell n) (fun _ => ()) (.const ..)
  have ms := t.castOut (.const ..) (fun _ => hb) (n := fun i => i) (by growth_bound)
  refine ((t.mark_step ms (fun _ => X.rise_v ..) w).symm.post (.const _ g)).cost.congr
    fun n => ?_
  rw [Category.assoc, hg, Category.comp_id]


include hs

/-- Laurent division carries globals into globals. On an expansion column
we can use the *same* representing section for all the places; hence projecting
to the quotient gives zero at every precision. -/
lemma into_globals [IsIso (m.system e s).arrow] :
    t.inclP.arrow ≫ inv (m.system e s).arrow ≫ p.projP.arrow = 0 := by
  apply t.detect
  intro b hb k
  let page := Span.castOut X q r hb
  have cov n : Covers s a (page n).b := by
    intro w hw
    exact ((X.bump_rise q r b n).away (show w ≠ v by rintro rfl; contradiction)).ge.trans (k hw)
  let F := full t hb k ≫ inv (m.system e s).arrow
  have rep : Approximates (fun n : ℕ => ell n) (fun n => fee c r n) (fun _ => F)
      (fun n => d.pull e (page n) ≫ full p (page n).hi (cov n)) := by
    apply sigma_precision
    intro w
    have := d.step_iso m e w
    refine (d.replay m e hb w (IsIso.hom_inv_id _)).cost.congr fun n => ?_
    dsimp only [F]
    rw [Category.assoc, back_proj m, ← Category.assoc, full_proj m,
      Category.assoc, full_proj m]
  have g : Costing (fun n : ℕ => ell n) (fun n => fee c r n)
      (fun _ => F ≫ p.projP.arrow) :=
    (rep.post (.const _ p.projP.arrow)).cost.congr fun n => by simp [full, p.ses.zero]
  rw [Limits.comp_zero, ← Category.assoc, ← Category.assoc]
  ext y x
  exact fee_zero (g.entry (.const ..) (.const ..))

lemma quotient_iso : IsIso (m.quotientP p t e).arrow := by
  have iso : IsIso (m.system e s).arrow :=
    sigma_iso (fun _ => m.αP e _) (m.system e s) fun _ => d.step_iso m e _
  have allow := ((X.fits e).refl a).off s
  exact p.ses.right_iso_of_back t.ses _ _ (d.into_globals m hs p t e)
    (ofLiteralEq (M.proj_actY N allow))

end Full
end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
