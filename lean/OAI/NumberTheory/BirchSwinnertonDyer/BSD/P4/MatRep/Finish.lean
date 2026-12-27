module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FeeBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Align
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Represents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup.Hat

/-!
# Transport on all profiles

* Realignment of jets and crystalline periods.
* Incorporating frames in endpoint order.
* Recombination.

Proof of the results in TransportBounds, TransportJet, TransportPeriod.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
open BSD.Common.Hodge BSD.P3 Disk AInf Function TopologicalSpace
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : LocalRep p ι} {h k : EdgeProfile p} {o : Dir}
    {S R : Type} [CommRing S] [CommRing R]
    {B C : MIso ι ι (Mer p)} {i j l r : ℤ}

/-! ## Twisting frames -/

namespace Twist

variable (σ : WeilGroup p)

abbrev act := galtPlus (WeilGroup.gal σ)
abbrev hat := σ.hat.toRingHom

lemma unact (a : BDRPlus p) : act σ (act σ⁻¹ a) = a := by
  change WeilGroup.gal σ • WeilGroup.gal σ⁻¹ • a = a
  rw [map_inv, smul_inv_smul]

lemma jet (hb : X.IsFrame j B) (hi : i < j) (v : DR (base p) X.V) :
    act σ ∘ X.jet (i+σ.deg) (X.weilFrame σ⁻¹ B) v = X.jet i B v := by
  rw [show σ.deg = - (σ⁻¹).deg by simp]
  change act σ ∘ X.jet _ (X.galFrame _ (B.map (Mer.phi p _))) v = _
  rw [(hb.phi _).jet_gal (add_lt_add_left hi _), hb.jet_phi hi]
  exact funext fun _ => unact _ _

abbrev dry (p : Nat.Primes) (j : ℤ) := Cut.least p j
abbrev wet (j : ℤ) := Cut.least p (j+σ.deg)

lemma dvd_smul (g : Gp p) (r : ℚ≥0) : zPow p r ∣ g • zPow p r := by
  rw [zPow, ← teich_smul]
  apply map_dvd
  apply LocalInt.dvd_iff.mpr
  change ‖(g • pFlatPow p r).val‖ ≤ _
  rw [TiltInt.coe_smul]
  exact ((isometry_smul _ g).norm_map_of_map_zero (smul_zero _) _).le

def drip (j : ℤ) : (wet σ j).D →+* (dry p j).D :=
  Disc.map p _ _ (hat σ) (by
    change zPow _ ((p : ℚ≥0)^(j-1)) ∣ σ.hat (zPow _ ((p : ℚ≥0)^(j+σ.deg-1)))
    rw [WeilGroup.hat_zPow, ← zpow_add₀ (by exact_mod_cast p.2.ne_zero),
      show j+σ.deg-1 + -σ.deg = j-1 by omega]
    exact dvd_smul ..)

lemma drip_of (a) : drip σ j ((wet σ j).of a) = (dry p j).of (σ.hat a) := Disc.map_of ..

lemma drip_leg (hi : i < j) (u) :
    (dry p j).leg hi (drip σ j u) =
      act σ ((wet σ j).leg (add_lt_add_left hi σ.deg) u) := by
  rw [(wet σ j).leg_unique _ (((act σ⁻¹).comp ((dry p j).leg hi)).comp (drip σ j)) (by
    intro a
    rw [RingHom.comp_apply, drip_of, RingHom.comp_apply, Cut.leg_of, WeilGroup.hat_apply,
      legPlus_smul, legPlus_phi, sub_neg_eq_add]
    change WeilGroup.gal σ⁻¹ • (_ : BDRPlus p) = _
    rw [map_inv, inv_smul_smul])]
  exact (unact σ _).symm

lemma series (hb : X.IsFrame j B) (v : X.DC) :
    drip σ j ∘ X.series (wet σ j) (X.weilFrame σ⁻¹ B) (X.frob σ.deg v) =
      X.series (dry p j) B v := by
  have hi : j-1 < j := by omega
  apply ((dry p j).leg_injective hi).comp_left
  let w := X.series (wet σ j) (X.weilFrame σ⁻¹ B) (X.frob σ.deg v)
  calc
    _ = act σ ∘ (wet σ j).leg (add_lt_add_left hi σ.deg) ∘ w := funext fun _ => drip_leg ..
    _ = _ := by
      dsimp only
      rw [(hb.weil_inv σ).leg_series le_rfl, hb.leg_series le_rfl, specialize_frob,
        add_sub_cancel_right, Twist.jet σ hb hi]

lemma period (hb : X.IsFrame j B) (v : X.DC) (f : AInf p →+* S)
    (hp : IsUnit (p : S)) (hz : IsNilpotent (f (z p)))
    (hz' : IsNilpotent ((f.comp (hat σ)) (z p))) :
    X.period (j+σ.deg) (X.weilFrame σ⁻¹ B) (f.comp (hat σ)) (X.frob σ.deg v) =
      X.period j B f v := by
  obtain ⟨k, rfl⟩ := (dry p j).factor hp hz
  have e : (k.comp _).comp (hat σ) = (k.comp (drip σ j)).comp (wet σ j).of :=
    RingHom.ext fun _ => congrArg k (drip_of ..).symm
  rw [e] at hz' ⊢
  rw [← hb.eval_series le_rfl k hz, ← (hb.weil_inv σ).eval_series le_rfl _ hz',
    ← Twist.series σ hb]; rfl

end Twist

/-! ## Full rules and their recombination -/

section

variable {A A' : Type} [CommRing A] [CommRing A']

/-- Defect in carrying columns between the endpoints. -/
def defct (o : Dir) (T : Matrix ι ι A) (w : A) (f : A →+* S) (x y : ι → S) (a : ι) :=
  (T.map f *ᵥ o.src x y - f w • o.dest x y) a

omit [DecidableEq ι] in
lemma post_defct (T : Matrix ι ι A) (w : A)
    (u : S →+* R) (f : A →+* S) (x y : ι → S) (a : ι) :
    u (defct o T w f x y a) = defct o T w (u.comp f) (u ∘ x) (u ∘ y) a := by
  rw [defct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, u.map_mulVec, map_mul]
  cases o <;> rfl

omit [DecidableEq ι] in
lemma pre_defct (T : Matrix ι ι A) (w : A) (r : A →+* A')
    {f : A →+* S} {f' : A' →+* S} (e : ∀ b, f' (r b) = f b) (x y : ι → S) (a : ι) :
    defct o T w f x y a = defct o (T.map r) (r w) f' x y a := by
  rw [show f = f'.comp r from RingHom.ext fun _ => (e _).symm]; rfl

end

/-- A transport problem on a profile. -/
structure Task (X : LocalRep p ι) (h : EdgeProfile p) where
  o : Dir
  i : ℤ
  j : ℤ
  B : MIso ι ι (Mer p)
  C : MIso ι ι (Mer p)
  wx : X.IsFrame i B
  wy : X.IsFrame j C
  wt : ∃ m : ℕ, X.DRWeights 0 m
  covers : o.Covers h i j

def Compatible (h : EdgeProfile p) (vx vy : X.DC) :=
  ∀ d ∈ h.degrees, vx = X.frob (-d) vy

namespace Task
variable (t : X.Task h)

abbrev Valid (w : h.R) (T : Matrix ι ι h.R) :=
  X.IsClear h t.o t.B t.C w T

abbrev periodDefect (T : Matrix ι ι h.R) (w : h.R) (f : h.R →+* S) (vx vy : X.DC) :=
  defct t.o T w f
    (X.period t.i t.B (f.comp h.x.toRingHom) vx)
    (X.period t.j t.C (f.comp h.y.toRingHom) vy)

def res (le : k ≤ h) : X.Task k :=
  ⟨t.o, t.i, t.j, t.B, t.C, t.wx, t.wy, t.wt, t.covers.mono le⟩

def align (σ : WeilGroup p) : X.Task (h.align σ) :=
  ⟨t.o, t.i, t.j+σ.deg, t.B, X.weilFrame σ⁻¹ t.C, t.wx, t.wy.weil_inv σ, t.wt, t.covers.align σ⟩

end Task

structure Rules (X : LocalRep p ι) (h : EdgeProfile p) : Prop where
  jet (t : X.Task h) {w T} (ht : t.Valid w T) {l r : ℤ} (hl : l < t.i) (hr : r < t.j)
    {S : Type} [CommRing S] {f : h.R →+* S} {x y : BDRPlus p →+* S}
    (test : h.LegTest l r f x y) (v : DR (base p) X.V) (a : ι) :
    defct t.o T w f (x ∘ X.jet l t.B v) (y ∘ X.jet r t.C v) a = 0
  period (t : X.Task h) {w T} (ht : t.Valid w T)
    {S : Type} [CommRing S] (f : h.R →+* S) (hp : IsUnit (p : S)) (hz : IsNilpotent (f h.X))
    {vx vy} (hv : Compatible h vx vy) (a : ι) :
    t.periodDefect T w f vx vy a = 0

namespace Rules

lemma zero (X : LocalRep p ι) : X.Rules 0 where
  jet := by
    intro _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _
    have := f.codomain_trivial
    exact Subsingleton.elim ..
  period := by
    intro _ _ _ _ _ _ f _ _ _ _ _ _
    have := f.codomain_trivial
    exact Subsingleton.elim ..

section
variable (t : X.Task h) {w : h.R} {T : Matrix ι ι h.R} (ht : t.Valid w T)
    {U : Clopens (WeilGroup p)} (rule : X.Rules (h.restrict U))

include ht rule

lemma jet_van (hl : l < t.i) (hr : r < t.j)
    {f : h.R →+* S} {x y : BDRPlus p →+* S} (test : h.LegTest l r f x y)
    (v : DR (base p) X.V) (a : ι) :
    h.VanOn U f (defct t.o T w f (x ∘ X.jet l t.B v) (y ∘ X.jet r t.C v) a) := by
  intro R _ u f' e
  have le := h.restrict_le U
  rw [post_defct, pre_defct _ _ (h.res _ le).toRingHom (f' := f') e]
  exact rule.jet (t.res le) (ht.res le) hl hr (test.factor le u f' e) v a

variable (f : h.R →+* S) (hp : IsUnit (p : S)) (hz : IsNilpotent (f h.X))
    {vx vy : X.DC}
include hp hz

omit ht rule in
lemma period_post (u : S →+* R) (a : ι) :
    u (t.periodDefect T w f vx vy a) = t.periodDefect T w (u.comp f) vx vy a := by
  have hy : IsNilpotent ((f.comp h.y.toRingHom) (z p)) := nil_face f hz .toY
  rw [Task.periodDefect, post_defct, t.wx.map_period hp hz, t.wy.map_period hp hy]
  rfl

lemma period_van (hv : Compatible h vx vy) (a : ι) :
    h.VanOn U f (t.periodDefect T w f vx vy a) := by
  intro R _ u f' e
  let k := h.restrict U
  have le : k ≤ h := h.restrict_le U
  have ex (b) : u (f (h.x b)) = f' (k.x b) := by rw [← e, EdgeProfile.res_x]
  have ey (b) : u (f (h.y b)) = f' (k.y b) := by rw [← e, EdgeProfile.res_y]
  have hz' : IsNilpotent (f' k.X) := by rw [EdgeProfile.X, ← ex]; exact hz.map u
  rw [period_post t f hp hz, Task.periodDefect,
    pre_defct _ _ (h.res _ le).toRingHom (f' := f') e,
    show (u.comp f).comp h.x.toRingHom = f'.comp k.x.toRingHom from RingHom.ext ex,
    show (u.comp f).comp h.y.toRingHom = f'.comp k.y.toRingHom from RingHom.ext ey]
  refine rule.period (t.res le) (ht.res le) f' (by rw [← map_natCast u]; exact hp.map u) hz' ?_ a
  exact fun d m => hv d (h.height_pos.mp ((k.height_pos.mpr m).trans_le (EdgeProfile.height_mono le d)))

end

lemma split (U : Clopens (WeilGroup p)) (l : X.Rules (h.restrict U)) (r : X.Rules (h.restrict Uᶜ)) :
    X.Rules h where
  jet := by
    intro t w T ht _ _ hl hr _ _ f x y test v a
    obtain ⟨d, hd⟩ := h.stitch U
    apply (test.unit_X.pow d).mul_left_cancel
    rw [mul_zero]
    exact hd f _ (l.jet_van t ht hl hr test v a) (r.jet_van t ht hl hr test v a)
  period := by
    intro t w T ht _ _ f hp hz vx vy hv a
    obtain ⟨_, _, g, u, rfl, hp', hz', van⟩ := h.stitch_thicken U f hp hz
    rw [← period_post t g hp' hz']
    exact van _ (l.period_van t ht g hp' hz' hv a) (r.period_van t ht g hp' hz' hv a)

section

variable (σ : WeilGroup p) (f : h.R →+* S)

def back := f.comp (h.alignEquiv σ).symm.toAlgHom.toRingHom

lemma back_comm (b) : back σ f (h.alignEquiv σ b) = f b :=
  congrArg f ((h.alignEquiv σ).symm_apply_apply _)

lemma back_x (a) : back σ f ((h.align σ).x a) = f (h.x a) := by
  rw [← h.alignEquiv_x, back_comm]

lemma back_y :
    (back σ f).comp (h.align σ).y.toRingHom =
      (f.comp h.y.toRingHom).comp (Twist.hat σ) := by
  refine RingHom.ext fun a => ?_
  change back σ f ((h.align σ).y a) = f (h.y (σ.hat a))
  rw [← back_comm σ f, h.alignEquiv_y, RingEquiv.symm_apply_apply]

lemma comp_align {vx vy : X.DC} (hv : Compatible h vx vy) :
    Compatible (h.align σ) vx (X.frob σ.deg vy) := by
  intro d m
  rw [← EdgeProfile.height_pos, EdgeProfile.height_align] at m
  rw [hv _ (h.height_pos.mp m), frob, frob, frob, ← LinearEquiv.mul_apply, ← zpow_add,
    show -(d-σ.deg) = -d+σ.deg by omega]

lemma align (hrule : X.Rules (h.align σ)) : X.Rules h where
  jet := by
    intro t w T ht l r hl hr _ _ f x y test v a
    rw [pre_defct _ _ (h.alignEquiv σ).toAlgHom.toRingHom (back_comm σ f),
      ← Twist.jet σ t.wy hr]
    exact hrule.jet (t.align σ) ((X.isClear_align h σ).mpr ht)
      hl (add_lt_add_left hr _) (test.align σ) v a
  period := by
    intro t w T ht _ _ f hp hz vx vy hv a
    have hz' : IsNilpotent (back σ f (h.align σ).X) := by
      rw [EdgeProfile.X, back_x]; exact hz
    have ex : (back σ f).comp (h.align σ).x.toRingHom = f.comp h.x.toRingHom :=
      RingHom.ext (back_x σ f)
    rw [Task.periodDefect, pre_defct _ _ (h.alignEquiv σ).toAlgHom.toRingHom (back_comm σ f),
      ← ex, ← Twist.period σ t.wy vy _ hp (by exact nil_face f hz .toY) (by
        rw [← back_y]; exact nil_face _ hz' .toY), ← back_y]
    exact hrule.period (t.align σ) ((X.isClear_align h σ).mpr ht) (back σ f) hp hz' (comp_align σ hv) a

end
end Rules

/-! ## On one branch -/

lemma active (hd : h.OnDegree 0) (nz : h ≠ 0) : (0 : ℤ) ∈ h.degrees := by
  obtain ⟨g, hg⟩ := h.support_nonempty.mpr nz
  exact h.mem_degrees.mpr ⟨g, hg, hd g hg⟩

/-- Existence of matching semistable bases on this branch. -/
def SeedMatches (X : LocalRep p ι) (h : EdgeProfile p) :=
  ∃ s t : X.Seed, ∀ g ∈ h.support, s.move (WeilGroup.gal g) = t

namespace Task
variable (t : X.Task h) (hd : h.OnDegree 0) (nz : h ≠ 0) (g : X.SeedMatches h)

def bank : Bank h :=
  ⟨t.o.dest t.i t.j, hd, by simpa only [sub_zero] using
    (t.covers 0 (active hd nz)).2⟩

def scene : ((t.bank hd nz).duet X).Scene where
  o := t.o
  dst := ⟨t.o.dest t.i t.j, t.o.dest t.B t.C, (by
    cases t.o
    · exact t.wx
    · exact t.wy), _, t.wt.choose_spec⟩
  src := ⟨t.o.src t.i t.j, t.o.src t.B t.C, (by
    cases t.o
    · exact t.wy
    · exact t.wx), _, t.wt.choose_spec⟩
  le := by simpa only [sub_zero] using (t.covers 0 (active hd nz)).1
  hd := le_rfl
  has := by
    obtain ⟨s,t,e⟩ := g
    refine ⟨⟨fun o => o.dest t s, ?_⟩⟩
    rintro _ ⟨_,m,rfl⟩
    exact e _ m

lemma clear_iff {w P} : (t.scene hd nz g).Clear w P ↔ t.Valid w P := by
  rcases t with ⟨o, _⟩
  cases o <;> rfl

end Task

lemma Task.bound (t : X.Task h) (hd : h.OnDegree 0) (g : X.SeedMatches h)
    (q : ℚ≥0) (hq : h.height 0 < q ∨ X.IsCris) : ∃ T, t.Valid (h.x (zPow p q)) T := by
  by_cases nz : h = 0
  · subst h; exact ⟨0, Matrix.ext fun _ _ => Subsingleton.elim ..⟩
  obtain ⟨P,c,_⟩ := (t.scene hd nz g).clear_and_whole hq
  exact ⟨P,(t.clear_iff ..).mp c⟩

lemma Rules.onBranch (hd : h.OnDegree 0) (g : X.SeedMatches h) : X.Rules h := by
  by_cases nz : h = 0
  · subst h; exact .zero _
  constructor
  · intro t w T ht l r hl hr S _ f x y test v a
    by_cases e : l ≠ r
    · have := test.mismatch_zero hd e
      exact Subsingleton.elim ..
    obtain rfl := not_ne_iff.mp e
    rw [defct, Pi.sub_apply, sub_eq_zero]
    have li : l < t.o.src t.i t.j := by cases t.o <;> assumption
    have := congrFun ((t.scene hd nz g).on_jet ((t.clear_iff ..).mpr ht) li test v) a
    rcases t with ⟨o, _⟩
    cases o <;> exact this
  · intro t w T ht _ _ f hp hz vx vy hv a
    have e := hv _ (active hd nz)
    rw [frob, neg_zero, zpow_zero] at e
    change vx = vy at e
    rw [e, Task.periodDefect, defct, Pi.sub_apply, sub_eq_zero]
    have := congrFun ((t.scene hd nz g).on_period ((t.clear_iff ..).mpr ht) f hp hz vy) a
    rcases t with ⟨o, _⟩
    cases o <;> exact this

/-! ## Seeds yield branches -/

namespace Seed

variable (s : X.Seed)

lemma branch (t : X.Seed)
    (agree : ∀ g ∈ h.support, s.move (WeilGroup.gal g) = t) :
    X.SeedMatches h :=
  ⟨s,t,agree⟩

lemma loc : IsLocallyConstant (fun g => s.move (WeilGroup.gal g)) :=
  s.loc_move.comp_continuous WeilGroup.gal.continuous

include s

lemma rules_zero (hd : h.OnDegree 0) : X.Rules h := by
  refine h.local_induction (fun k _ => X.Rules k) (.zero _) (fun _ _ => Rules.split) ?_
  intro g _
  refine ⟨⟨_, s.loc.isClopen_fiber (s.move (WeilGroup.gal g))⟩, rfl, ?_⟩
  intro k le sub
  have b := s.branch (h := k) (s.move (WeilGroup.gal g)) (fun _ m => sub m)
  exact .onBranch (hd.mono le) b

lemma rules : X.Rules h := by
  refine h.local_induction (fun k _ => X.Rules k) (.zero _) (fun _ _ => Rules.split) ?_
  intro g _
  refine ⟨EdgeProfile.fiber p g.deg, rfl, fun k _ sub => ?_⟩
  obtain ⟨σ, e⟩ := WeilGroup.deg_surjective (p := p) (-g.deg)
  have kd : k.OnDegree g.deg := fun _ m => sub m
  exact .align σ (s.rules_zero (kd.align e))

end Seed

/-! ## Conclusions -/

lemma uniform_bound (K : Base p) :
    ∃ c : ℝ, 0 ≤ c ∧ (K = base p → c = 1) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : LocalRep p ι),
        IsST K (X.V.res K.iota) → X.SingleBound c := by
  let H := K.iota.toMonoidHom.range
  have ho : IsOpen (H : Set (Gp p)) := H.isOpen_of_mem_nhds (open_range K)
  have := QuotientGroup.discreteTopology ho
  have := H.quotient_finite_of_isOpen ho
  let tag (g : WeilGroup p) : Gp p ⧸ H := QuotientGroup.mk (WeilGroup.gal g)
  have ct : Continuous tag := QuotientGroup.continuous_mk.comp WeilGroup.gal.continuous
  obtain ⟨c, nn, one, bnd⟩ := exists_singleBound_of_branch tag (fun _ => ct.isOpen_preimage _ (isOpen_discrete _))
  refine ⟨c, nn, ?_, fun X st => bnd X ?_⟩
  · rintro rfl
    exact one fun _ => QuotientGroup.eq.mpr ⟨_, rfl⟩
  intro k o i j B C m hw hb hc cov hd hag q hq
  obtain ⟨s, fixed⟩ := hb.isDR.exists_seed_fixed st
  have br : X.SeedMatches k := by
    rcases hag with cr | ⟨t, ht⟩
    · exact s.branch s (fun _ _ => s.move_cris cr _)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    refine s.branch (s.move g) (fun u hu => Seed.ext ?_)
    obtain ⟨v, e⟩ := QuotientGroup.eq.mp (ht u hu).symm
    have e' : WeilGroup.gal u = g * K.iota v := by rw [show K.iota v = _ from e, mul_inv_cancel_left]
    rw [e', Seed.move_P, moveST_mul, fixed, Seed.move_P]
  have g := br
  exact Task.bound ⟨o, i, j, B, C, hb, hc, ⟨m, hw⟩, cov⟩ hd g q hq

lemma bound_proof (X : LocalRep p ι) : X.boundSet.Nonempty := by
  by_cases h : X.IsDR
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro _ _ _ _ _ _ _ _ _ hb; exact (h hb.isDR).elim
  obtain ⟨K, _, hK⟩ := h.potential
  rw [Base.res_base] at hK
  obtain ⟨c, nn, _, bnd⟩ := uniform_bound K
  exact ⟨_, nn, bnd X hK⟩

/-- Uniform bound across representations semistable over the same field. -/
lemma uniform_fee (K : Base p) :
    ∃ c : ℝ, 0 ≤ c ∧ (K = base p → c = 1) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : LocalRep p ι),
        IsST K (X.V.res K.iota) → X.fee ≤ c := by
  obtain ⟨c, nn, one, bnd⟩ := uniform_bound K
  refine ⟨_, nn, one, fun X st => ?_⟩
  rw [fee_eq]
  exact csInf_le X.bddBelow_boundSet ⟨nn, bnd X st⟩

lemma fee_le_one (h : IsST (base p) X.V) : X.fee ≤ 1 := by
  obtain ⟨c, _, one, bnd⟩ := uniform_fee (base p)
  rw [← one rfl]
  exact bnd X h

namespace IsClear

variable {w : h.R} {T : Matrix ι ι h.R} {m : ℕ}
    (ht : X.IsClear h o B C w T) (hw : X.DRWeights 0 m)
    (hb : X.IsFrame i B) (hc : X.IsFrame j C) (cov : o.Covers h i j)
include ht hw hb hc cov

lemma jet_proof {f : h.R →+* S} {x y : BDRPlus p →+* S}
    (test : h.LegTest l r f x y) (hl : l < i) (hr : r < j)
    (v : DR (base p) X.V) :
    let u := x ∘ X.jet l B v
    let u' := y ∘ X.jet r C v
    T.map f *ᵥ o.src u u' = f w • o.dest u u' := by
  obtain ⟨s⟩ := hb.isDR.exists_seed
  exact sub_eq_zero.mp (funext
    (s.rules.jet ⟨o, i, j, B, C, hb, hc, ⟨m, hw⟩, cov⟩ ht hl hr test v))

lemma period_proof {vx vy : X.DC} (hv : Compatible h vx vy)
    (f : h.R →+* S) (hp : IsUnit (p : S))
    (hz : IsNilpotent (f h.X)) :
    let x := X.period i B (f.comp h.x.toRingHom) vx
    let y := X.period j C (f.comp h.y.toRingHom) vy
    T.map f *ᵥ o.src x y = f w • o.dest x y := by
  obtain ⟨s⟩ := hb.isDR.exists_seed
  exact sub_eq_zero.mp (funext
    (s.rules.period ⟨o, i, j, B, C, hb, hc, ⟨m, hw⟩, cov⟩ ht f hp hz hv))

end IsClear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
