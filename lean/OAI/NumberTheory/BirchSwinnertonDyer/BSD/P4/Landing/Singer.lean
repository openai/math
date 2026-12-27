module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Dolphin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Bulb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardPrice

/-!
# Almost-local reading of compact layer increments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

variable {R : Realization} {p : Nat.Primes}

open Subobject

variable {X : Shore R} (Q : X.QPilot) {s t : ℝ} (k : s ≤ t)

abbrev crystal (X : Shore R) (s t : ℝ) : Current R := (gem R).obj (X.step s t)

/-- AQ Reading. -/
abbrev pinRead (r : ℝ) {b : Caps} (hb : (X.X r).High b) :
    ((X.X r).E b).rational ⟶ (X.step s t).rational :=
  (Q.atlas.read k).atE r hb

private def damp (X : Shore R) (s r : ℝ) (a : Caps) :
    (spinlow R).obj (X.Γ r a) ⟶
    (RCat.core R.W.tameA .H).obj ((X.X r).E (X.pad s r a)) :=
  (X.single.fleet.toPad (Raw.pack _) s r (.const _ a)).isRMap.toHom

lemma potable (r : ℝ) (a : Caps) : (Q.chart.board k r a).Potent := by
  have e : Q.chart.board k r a =
      (fogBase R).map (damp X (min s r) r a) ≫
        (cabin R).map (pinRead Q k r (X.pad_snd (min s r) r a)).viaΛ :=
    byLiteral (X.sound_formula (Raw.pack _) (Q.chart.read k) a (min_le_right s r)
      (Tide.Form.Vanishes.mono (Q.chart.step k).read_lo (min_le_left ..)))
  rw [e]
  exact (potent_forget ((hoist R.W .H).map (damp X _ _ _))).comp
    ((pinRead Q k _ _).potent_viaΛ .H)

def aboard (r : ℝ) (a : Caps) :
    (shoaling R).obj (X.Γ r a) ⟶ crystal X s t :=
  (Q.chart.board k r a).raiseStrong (potable ..)

lemma forget_aboard (r : ℝ) (a : Caps) :
    (weakens R).map (aboard Q k r a) = Q.chart.board k r a := rfl

variable (p)

abbrev globe (X : Shore R) (s t : ℝ) :=
  (keel R p).rev.obj (crystal X s t)

abbrev ice (X : Shore R) (s t : ℝ) : Knots R p :=
  Knot.tops _ _ (crystal X s t)

def ascend (r : ℝ) (a : Caps) : X.floe p r a ⟶ globe p X s t :=
  line p _ ≫ (keel R p).rev.map (aboard Q k r a)

lemma lash_ascend (r : ℝ) (a : Caps) :
    (coral p (X.Γ r a)).Lash (ice p X s t) (Q.chart.board k r a) (ascend p Q k r a) :=
  ⟨aboard Q k _ _, rfl, (comp_id _).symm⟩

lemma ascend_raise {r r' : ℝ} {a a' : Caps} (h : r ≤ r') (l : Below a a') :
    (surfaced R p).map (X.raise h l) ≫ ascend p Q k r' a' = ascend p Q k r a :=
  ((coral_map p _).comp (lash_ascend ..)).settle (lash_ascend ..)
    (Q.chart.raise_board ..)

lemma ascend_zero {r : ℝ} (l : r ≤ s) (a : Caps) : ascend p Q k r a = 0 :=
  (lash_ascend ..).settle (.zero ..) (Q.chart.board_zero _ l _)

open Mobile

variable {p} (m : X.Mobile p) (β : ℝ)

abbrev soloPatch :=
  m.islet (lone_depth p β)

lemma valid : Ripple.Valid (soloPatch m β) (fun r => ascend p Q k r (pdepth p β)) where
  inc h := by rw [islet_inc, ascend_raise]
  dies := ⟨_,ascend_zero _ _ _ le_rfl _⟩

def singer : Ripple (m.slot β) (globe p X s t) :=
  Ripple.lift (valid Q k m β)

lemma singer_dies : (singer Q k m β).Dies :=
  Ripple.lift_dies _

lemma singer_loc (r : ℝ) :
    (soloPatch m β).loc r ≫ (singer Q k m β).app r = ascend p Q k r (pdepth p β) :=
  Ripple.loc_lift (valid Q k m β) _

lemma singer_zero {r : ℝ} (h : r ≤ s) : (singer Q k m β).app r = 0 :=
  (singer_dies ..).app_zero (soloPatch m β) ((singer_loc ..).trans (ascend_zero _ _ _ h _))

variable {β} {a : Caps}

lemma singer_chord (r : ℝ) (l : Below a (pdepth p β)) (ok : a (.finite p) ≤ -β) :
    m.chord r ok ≫ (singer Q k m β).app r = ascend p Q k r a := by
  have e := m.chord_raise le_rfl l (le_refl ((m.slot β).U r 0)) ok (lone_depth p β).eq.le
  rw [ofLE_refl, comp_id, ← islet_chord m (lone_depth p β)] at e
  rw [e,assoc]
  rw [singer_loc, ascend_raise]

lemma lash_singer (r : ℝ) (l : a ≤ 0) (ok : a (.finite p) ≤ -β) :
    (coral p (X.Γ r a)).Lash (ice p X s t) (Q.chart.board k r a)
      (m.chord r ok ≫ (singer Q k m β).app r) := by
  rw [singer_chord Q k m r (fun v => pdepth_bound p β a l ok _)]
  exact lash_ascend ..

private lemma strike {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    {H J G : C} {g : G ⟶ H} {A : Local.Slot p H}
    (P : Local.Patch A g) {x y : Ripple A J} {s : ℝ}
    (xs : x.app s = 0) (ys : y.app s = 0)
    (c : ∀ r, P.loc r ≫ x.app r = P.loc r ≫ y.app r) :
    x = y := by
  have dies : (x-y).Dies := (Filter.eventually_le_atBot s).mono fun _ h => by
    rw [← (x-y).natural h, Ripple.sub_app, xs,ys,sub_self,comp_zero]
  rw [← sub_eq_zero]
  exact Ripple.ext fun r => dies.app_zero P (by rw [Ripple.sub_app,Preadditive.comp_sub,c,sub_self])

variable {γ : ℝ}

lemma defrost (h : γ ≤ β) (r : ℝ) :
    MapsTo (𝟙 _) ((m.slot β).U r 0) ((m.slot γ).U r 0) :=
  (MapsTo.id _).mono (m.anti h ..) le_rfl

lemma singer_defrost (h : γ ≤ β) :
    (singer Q k m γ).pre (Ripple.paths (defrost m h)) = singer Q k m β := by
  refine strike (soloPatch m β) ?_ (singer_zero _ _ _ _ le_rfl) ?_
  · rw [Ripple.pre_app _ _ (defrost m h _), singer_zero _ _ _ _ le_rfl, comp_zero]
  intro r
  rw [Ripple.pre_app _ _ (defrost m h _), singer_loc, ← assoc]
  let a := pdepth p β
  have ok : a (.finite p) ≤ -γ := (pdepth_apply p β).le.trans (neg_le_neg h)
  have e : (soloPatch m β).loc r ≫ (defrost m h r).restrict = m.chord r ok := by
    rw [← cancel_mono ((m.slot γ).U r 0).arrow,
      assoc, MapsTo.restrict_arrow, comp_id, islet_loc, chord_arrow]
  rw [e]
  exact singer_chord Q k m r (fun _ => pdepth_anti p h _) ok

lemma singer_anti (h : γ ≤ β) (r : ℝ) :
    ofLE _ _ (m.anti h r 0) ≫ (singer Q k m γ).app r = (singer Q k m β).app r := by
  have e : (defrost m h r).restrict = ofLE _ _ (m.anti h r 0) := by
    rw [← cancel_mono ((m.slot γ).U r 0).arrow]
    simp
  rw [← e, ← singer_defrost Q k m h, Ripple.pre_app _ _ (defrost m h _)]

lemma kills_anti (h : γ ≤ β) {q dly : ℕ} (g : (singer Q k m γ).Kills q dly) :
    (singer Q k m β).Kills q dly := by
  rw [← singer_defrost Q k m h]
  exact g.pre _ (fun _ => (comp_id _).trans (id_comp _).symm)

section
variable {A B C : Raw R.A} (p)

abbrev berg (A : Raw R.A) := (keel R p).rev.obj ((gem R).obj A)

def bridge (f : A.rational ⟶ B.rational) : berg p A ⟶ berg p B :=
  (keel R p).rev.map f.bulb

lemma lash_bridge (f : A.rational ⟶ B.rational) :
    (shell p A).full.Lash (shell p B).full ((cabin R).map f.viaΛ) (bridge p f) :=
  .top f.bulb

lemma bridge_comp (f : A.rational ⟶ B.rational) (g : B.rational ⟶ C.rational) :
    bridge p (f ≫ g) = bridge p f ≫ bridge p g := by
  rw [bridge, Proj.Hom.bulb_comp]
  exact Functor.map_comp ..

lemma bridge_shell (f : A ⟶ B) :
    (power R p).map f ≫ (shell p B).i = (shell p A).i ≫ bridge p f.rational :=
  (shellMoor R p).naturality f

lemma lash_to_bridge (f : A.rational ⟶ B.rational) :
    (shell p A).Lash (shell p B).full ((cabin R).map f.viaΛ) ((shell p A).i ≫ bridge p f) :=
  ((Knot.Lash.to_full _).comp (lash_bridge p f)).congr (id_comp _) rfl

end

section
variable {Y Z : Calm R} {y : Y.QPilot} {z : Z.QPilot} {f : Y ⟶ Z}
  (h : Calm.Legal y z f) (p)

abbrev ferryQ : (Y.step s t).rational ⟶ (Z.step s t).rational := h.map k

def cross : globe p Y.toShore s t ⟶ globe p Z.toShore s t :=
  bridge p (ferryQ k h)

lemma lash_cross :
    (ice p Y.toShore s t).Lash (ice p Z.toShore s t) ((cabin R).map (h.dmap k)) (cross p k h) := by
  rw [h.dmap_eq]
  exact lash_bridge p (ferryQ k h)

lemma ascend_cross {r u : ℝ} {b : Caps} (e : f.carry.Pays r a u b) :
    (surfaced R p).map e.sectionMap ≫ ascend p z k u b = ascend p y k r a ≫ cross p k h :=
  ((coral_map p _).comp (lash_ascend ..)).settle
    ((lash_ascend ..).comp (lash_cross ..)) (h.sectionMap_board k e)

variable {p} (μ : Y.Mobile p) (ν : Z.Mobile p)
  (e : f.carry.Spends (pdepth p β) (pdepth p γ))

include e in
lemma spend_map (r : ℝ) :
    MapsTo ((reefswell R p p).map f.carry) ((μ.slot β).U r 0) ((ν.slot γ).U r 0) :=
  μ.move ν (f.reaches r) (by simpa using e p)

lemma singer_cross :
    (singer z k ν γ).pre (Ripple.paths (spend_map μ ν e)) =
      (singer y k μ β).post (cross p k h) := by
  refine strike (s:=s) (soloPatch μ β) ?_ ?_ ?_
  · rw [Ripple.pre_app _ _ (spend_map μ ν e _), singer_zero _ _ _ _ le_rfl, comp_zero]
  · rw [Ripple.post_app, singer_zero _ _ _ _ le_rfl, zero_comp]
  intro r
  have w : f.carry.Pays r (pdepth p β) r (pdepth p γ) := ⟨f.reaches _,e⟩
  have c : (soloPatch μ β).loc r ≫ (spend_map μ ν e r).restrict =
      (surfaced R p).map w.sectionMap ≫ (soloPatch ν γ).loc r := by
    rw [islet_chord, islet_chord]
    exact μ.chord_map ν w ..
  rw [Ripple.post_app, ← assoc _ _ (cross ..), singer_loc,
    Ripple.pre_app _ _ (spend_map μ ν e _), ← assoc, c, assoc, singer_loc]
  exact ascend_cross p k h w

lemma app_cross (r : ℝ) :
    (spend_map μ ν e r).restrict ≫ (singer z k ν γ).app r =
      (singer y k μ β).app r ≫ cross p k h := by
  rw [← Ripple.post_app, ← singer_cross k h μ ν e]
  exact (Ripple.pre_app ..).symm
end

open SharedCat

variable (p) in
lemma single_limit {A B : Current R} {S : R.sat.RAb}
    {i : S ⟶ (keel R p).rev.obj A} (h : (keel R p).Tie i) (f : A ⟶ B) :
    ∃ n : ℕ, imageSubobject (i ≫ (keel R p).rev.map f) ≤
      Adic.scale p (-n) ((keel R p).wt B) := by
  obtain ⟨d,pos,dc⟩ := (potent_forget f).clear
  obtain ⟨n,_,hn⟩ := (keel R p).int_pow p.prop d pos
    ((obeys R p).integral (f := d • f) dc)
  use n
  rw [image_comp,h.wt_eq]
  rw [Adic.scale_neg_nat, ← push_le_iff_le_pull, ← push_comp, Preadditive.comp_nsmul,
    comp_id, ← Functor.map_nsmul]
  exact hn

variable (β) in
lemma singer_wash (pos : 0 ≤ s) :
    (singer Q k m β).Wash ((keel R p).wt (crystal X s t)) := by
  refine Ripple.wash_of_zero (singer_zero _ _ _ _ pos) fun r => ?_
  rw [← (singer_dies ..).range (soloPatch m β) r, singer_loc]
  exact single_limit _ (coral_tie ..) (aboard ..)

lemma ascend_flot (r : ℝ) (a : Caps) {b : Caps} (hb : (X.X r).High b) (l : Below b a) :
    X.flot p a hb l ≫ ascend p Q k r a = (shell p _).i ≫ bridge p (pinRead Q k r hb) := by
  exact (((shell_open p _).comp (coral_map p (X.embed r a hb l))).comp (lash_ascend ..)).settle
    (lash_to_bridge ..) (by erw [id_comp]; exact Q.chart.embed_board k hb l)

section
variable {A B D : Raw R.A} (p)

def glaze (f : A.rational ⟶ D.rational) :
    (power R p).obj A ⟶ berg p D := (shell p A).i ≫ bridge p f

lemma glaze_comp (f : A.rational ⟶ B.rational) (g : B.rational ⟶ D.rational) :
    glaze p (f ≫ g) = glaze p f ≫ bridge p g := by
  rw [glaze, bridge_comp]
  exact (assoc ..).symm

lemma glaze_pre (a : A ⟶ B) (g : B.rational ⟶ D.rational) :
    glaze p (a.rational ≫ g) = (power R p).map a ≫ glaze p g := by
  rw [glaze_comp, glaze, ← bridge_shell]
  exact assoc ..

lemma glaze_limit (f : A.rational ⟶ D.rational) :
    ∃ n : ℕ, imageSubobject (glaze p f) ≤
      Adic.scale p (-n) ((keel R p).wt ((gem R).obj D)) :=
  single_limit p (shell_tie ..) f.bulb

lemma glaze_eq {W : R.sat.RAb} (u : W ⟶ (power R p).obj A) (v : W ⟶ (power R p).obj B)
    {f : A.rational ⟶ D.rational} {g : B.rational ⟶ D.rational}
    {d : ℕ} (hd : 0 < d) {a : A ⟶ D} {b : B ⟶ D}
    (ha : a.rational = d • f) (hb : b.rational = d • g)
    (e : ∀ n, u ≫ sampleπ p A n ≫ (sampleAt R p n).map a =
      v ≫ sampleπ p B n ≫ (sampleAt R p n).map b) :
    u ≫ glaze p f = v ≫ glaze p g := by
  refine sample_eq p f.bulb g.bulb u v hd ?_ ?_ e
  · exact (congrArg Proj.Hom.bulb ha).trans (Proj.Hom.bulb_nsmul ..)
  · exact (congrArg Proj.Hom.bulb hb).trans (Proj.Hom.bulb_nsmul ..)

lemma glaze_compare (u : (power R p).obj A ⟶ (power R p).obj B)
    {Z : Raw R.A} (a : A ⟶ Z) (b : B ⟶ Z) (g : Z.rational ⟶ D.rational)
    (e : ∀ n, sampleπ p A n ≫ (sampleAt R p n).map a =
      u ≫ sampleπ p B n ≫ (sampleAt R p n).map b) :
    glaze p (a.rational ≫ g) = u ≫ glaze p (b.rational ≫ g) := by
  have eq : (power R p).map a = u ≫ (power R p).map b :=
    sample_ext p fun n => by rw [assoc,sample_natural,sample_natural,e]
  rw [glaze_pre,glaze_pre,eq,assoc]

end
/-- Every reading within the grid kills the grid annihilator. -/
def Resonant (Q : X.QPilot) (m : X.Mobile p) (dly : ℕ) : Prop :=
  ∀ ⦃s t : ℝ⦄ (k : s ≤ t) ⦃q : ℕ⦄, 0 ≤ s → t ≤ Local.grid p q →
    (singer Q k m 0).Kills q dly

variable {dly : ℕ}

lemma Resonant.more {m : X.Mobile p} {Q : X.QPilot} (h : Resonant Q m dly)
    {w : ℕ} (l : dly ≤ w) : Resonant Q m w :=
  fun {_ _} k {_} lo hi _ => fugue_more p (h k lo hi _) l

lemma Resonant.at_depth {m : X.Mobile p} {Q : X.QPilot} (h : Resonant Q m dly)
    (k : s ≤ t) {q : ℕ} (lo : 0 ≤ s) (hi : t ≤ Local.grid p q) (d : 0 ≤ β) :
    (singer Q k m β).Kills q dly :=
  kills_anti _ k m d (h k lo hi)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
