module
public import OAI.NumberTheory.HeckeWeil.G.Whiten
public import OAI.NumberTheory.BSD.RADCOM.C02.Anchor

/-!
# Arrows preserving the strengthened anchoring laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

open Scene

variable {s : Scale} {F : Frame}

section Laws

variable {r : Recode (frame s) F} {W : Web F}
  {c : ∀ A : Reg s, ℝ → W (r A)} {ok : ℝ → Prop}

lemma AnchorLaws.change_recode {r' : Recode (frame s) F}
    {c' : ∀ A : Reg s, ℝ → W (r' A)}
    (hr : r = r') (hc : HEq c c') (h : AnchorLaws r c ok) :
    AnchorLaws r' c' ok := by
  cases hr; cases hc; exact h

lemma AnchorLaws.smaller {ok' : ℝ → Prop} (h : AnchorLaws r c ok)
    (k : ∀ t, ok' t → ok t) : AnchorLaws r c ok' where
  zero := h.zero
  speed _ _ _ ht hu := h.speed _ (k _ ht) (k _ hu)
  center _ _ ht := h.center _ (k _ ht)
  act g _ ht := h.act g (k _ ht)
  ten _ _ _ ht := h.ten _ _ (k _ ht)
  control f _ _ ht hu := h.control f (k _ ht) (k _ hu)
  ea x f p _ ht := h.ea x f p (k _ ht)

variable {R : ∀ A, Set (W A)} [∀ A, Region.Pointed (R A)] [Subweb R]

lemma AnchorLaws.mono_at {c' : ∀ A : Reg s, ℝ → W (r A)} (h : AnchorLaws r c ok)
    (h0 : ok 0) (e : ∀ A t, ok t → c' A t = c A t) : AnchorLaws r c' ok where
  zero A := (e A 0 h0).trans (h.zero _)
  speed _ _ _ ht hu := by rw [e _ _ ht, e _ _ hu]; exact h.speed _ ht hu
  center _ _ ht := (e _ _ ht).symm ▸ h.center _ ht
  act g _ ht := by rw [e _ _ ht, e _ _ ht]; exact h.act g ht
  ten _ _ _ ht := by rw [e _ _ ht, e _ _ ht, e _ _ ht]; exact h.ten _ _ ht
  control f _ _ ht hu := by rw [e _ _ ht, e _ _ hu]; exact h.control f ht hu
  ea x f p _ ht := by rw [e _ _ ht, e _ _ ht]; exact h.ea x f p ht

lemma AnchorLaws.in_subweb {c : ∀ A : Reg s, ℝ → W.sub R (r A)}
    (h : AnchorLaws r (fun A t => (c A t).val) ok) :
    AnchorLaws r c ok where
  zero _ := Region.ext (h.zero _)
  speed _ _ _ ht hu := h.speed _ ht hu
  center _ _ ht := h.center _ ht
  act g _ ht := Region.ext (h.act g ht)
  ten _ _ _ ht := Region.ext (h.ten _ _ ht)
  control f _ _ ht hu htu := Region.ext (h.control f ht hu htu)
  ea x f p _ ht := h.ea x.val f p ht

end Laws

namespace Gaussian
variable {P : Type} {ν : P → ℝ} {S T V : Scene ν F}

/-- A link transports full anchors on any recoded registers.

The key requirement is preservation of control displacement on
the new spaces, even though they may have more registers. -/
def LinkRelays {W : Web S.st.F} {D : Web T.st.F} (a : Link S T W D) : Prop :=
  ∀ {s : Scale} (r : Recode (frame s) F) (c : ∀ A : Reg s, ℝ → W (S.r (r A))),
    AnchorLaws (r.trans S.r) c (fun _ => True) →
    AnchorLaws (r.trans T.r) (fun A t => a.pt (c A t)) (fun _ => True)

structure Relays (a : Arrow S T) : Prop where
  gen : LinkRelays a.gen
  loc (v : P) : LinkRelays (a.loc v)

lemma Relays.refl (S : Scene ν F) : Relays (Arrow.refl S) :=
  ⟨fun _ _ h => h, fun _ => fun _ _ h => h⟩

lemma Relays.trans {a : Arrow S T} {b : Arrow T V} (ha : Relays a) (hb : Relays b) :
    Relays (a.trans b) where
  gen r _ h := hb.gen r _ (ha.gen r _ h)
  loc v _ r _ h := hb.loc v r _ (ha.loc v r _ h)

section step

variable {s₀ t₀ : Stage ν}

def EmbRelays {F H : Frame} {W : Web F} {D : Web H}
    {k : Recode F H} (e : CEmb W D k) : Prop :=
  ∀ {s : Scale} (r : Recode (frame s) F) (c : ∀ A : Reg s, ℝ → W (r A)),
    AnchorLaws r c (fun _ => True) →
    AnchorLaws (r.trans k) (fun A t => e.pt (c A t)) (fun _ => True)

structure StepRelays (e : Step s₀ t₀) : Prop where
  gen : EmbRelays e.gen
  loc (v : P) : EmbRelays (e.loc v)

lemma Relays.step {T : Scene ν s₀.F} {a : Arrow (start s₀) T}
    (ha : Relays a) : StepRelays a.step where
  gen r _ h := ha.gen r _ (h.change_recode (r.trans_refl).symm HEq.rfl)
  loc v _ r _ h := ha.loc v r _ (h.change_recode (r.trans_refl).symm HEq.rfl)

lemma StepRelays.liftWith {e : Step S.st t₀} (h : StepRelays e) (f) :
    Relays (S.liftArrowWith e f) where
  gen r _ hc := (h.gen _ _ hc).change_recode (r.trans_assoc ..) HEq.rfl
  loc v _ r _ hc := (h.loc v _ _ hc).change_recode (r.trans_assoc ..) HEq.rfl

lemma StepRelays.lift {e : Step S.st t₀} (h : StepRelays e) :
    Relays (S.liftArrow e) := h.liftWith _

variable {H : Frame} {W : Web F} {D : Web H}
  {k : Recode F H} {r : Recode (frame s) F}
  {A B : Reg s}

open Web

lemma joint_trans (r : Recode (frame s) F) (k : Recode F H) (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    joint (r.trans k) g = k.zip _ _ ≫ᵍ k.map (joint r g) ≫ᵍ (k.zip _ _)⁻¹ᵍ := by
  simp only [joint, Recode.trans_zip, Recode.trans_map, Frame.inv_seq, Frame.seq_seq,
    Recode.map_seq, Recode.map_inv]

lemma laws_of_emb [CompleteCat W] (e : CEmb W D k) {c : ∀ A : Reg s, ℝ → W (r A)}
    (h : AnchorLaws r c (fun _ => True))
    (ea : ∀ {A B C : Reg s} {E : H} (x : D (E ▣ k (r A)))
      (f : Value A B) (p : ∀ i, B i → (C i ≃ C i)) (t : ℝ),
      defect (r.trans k) (Gate.ctrl (fun i a => p i (f i a))) x (e.pt (c C t)) ≤
        16 * defect (r.trans k) (Gate.shear f) x (e.pt (c B t))) :
    AnchorLaws (r.trans k) (fun A t => e.pt (c A t)) (fun _ => True) where
  zero _ := by rw [h.zero, e.zero]
  speed _ _ _ ht hu := by rw [e.dist (h.center _ ht) (h.center _ hu), h.speed _ ht hu]
  center _ _ ht := e.center (h.center _ ht)
  act g _ ht := by
    rw [Recode.trans_map, ← e.act _ (h.center _ ht), h.act g ht]
  ten _ _ _ ht := by
    rw [Recode.trans_zip, act_seq, ← e.ten (h.center _ ht) (h.center _ ht),
      ← e.act _ ((h.center _ ht).ten (h.center _ ht)), h.ten _ _ ht]
  control f _ _ ht hu htu := by
    rw [joint_trans, act_seq, act_seq, ← e.ten (h.center _ ht) (h.center _ hu),
      ← e.act _ ((h.center _ ht).ten (h.center _ hu)), h.control f ht hu htu,
      e.ten (h.center _ ht) (h.center _ hu), inv_act]
  ea x f p t _ := ea x f p t

end step

section

open Ultra OAI.NumberTheory.Transcendence.Schanuel.CAT.UL Filter Topology

variable {ι : Type 1} {U : Ultrafilter ι}

section

variable {K : ι → Frame} {W : ∀ i, Web (K i)}

lemma joint_into (r : ∀ i, Recode (Ent.frame s) (K i))
    {A B : Reg s} (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    joint (into U r) g = total U (fun i => joint (r i) g) := by
  simp only [joint, into, inv_total, seq_total]

lemma extra_into (r : ∀ i, Recode (Ent.frame s) (K i))
    {A B : Reg s} {D : Ultra.frame U K} (g : Gate (A ×ₑ B) (A ×ₑ B)) :
    extra (D := D) (into U r) g = total U (fun i => extra (r i) g) := by
  simp only [extra, joint_into, assoc_total, id_total, inv_total, par_total, seq_total]
  rfl

lemma defect_into (r : ∀ i, Recode (Ent.frame s) (K i))
    {A B : Reg s} {D : Ultra.frame U K} (g : Gate (A ×ₑ B) (A ×ₑ B))
    {a : web U W (D ▣ into U r A)} {b : web U W (into U r B)}
    {x : ∀ i, W i (D i ▣ r i A)} {y : ∀ i, W i (r i B)}
    (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun i => defect (r i) g (x i) (y i)) U (𝓝 (defect (into U r) g a b)) := by
  rw [defect, extra_into]
  exact (hx.gten hy).dist ((hx.gten hy).gact _)

lemma laws_into {ok : ℝ → Prop} (h0 : ok 0)
    (r : ∀ i, Recode (Ent.frame s) (K i))
    (c : ∀ i, ∀ A : Reg s, ℝ → W i (r i A))
    (h : ∀ᶠ i in U, AnchorLaws (r i) (c i) ok)
    {d : ∀ A : Reg s, ℝ → web U W (into U r A)}
    (hd : ∀ A t, ok t → Lim (fun i => c i A t) (d A t)) :
    AnchorLaws (into U r) d ok where
  zero A := (hd A 0 h0).eq_of_ae lim_zero (h.mono fun _ hi => hi.zero A)
  speed A _ _ ht hu := tendsto_nhds_unique (((hd A _ ht).dist (hd A _ hu)).pow 2)
    (tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.speed A ht hu).symm))
  center _ _ ht := (hd _ _ ht).center (h.mono fun _ hi => hi.center _ ht)
  act g _ ht := ((hd _ _ ht).gact (fun i => (r i).map g.up)).eq_of_ae
    (hd _ _ ht) (h.mono fun _ hi => hi.act g ht)
  ten A B _ ht := (((hd A _ ht).gten (hd B _ ht)).gact
    (fun i => (r i).zip A B)).eq_of_ae (hd _ _ ht) (h.mono fun _ hi => hi.ten A B ht)
  control f _ _ ht hu htu := by
    rw [joint_into]
    exact (((hd _ _ ht).gten (hd _ _ hu)).gact _).eq_of_ae ((hd _ _ ht).gten (hd _ _ hu))
      (h.mono fun _ hi => hi.control f ht hu htu)
  ea x f p t ht := le_of_tendsto_of_tendsto
    (defect_into r _ x.lim_rep (hd _ _ ht))
    ((defect_into r _ x.lim_rep (hd _ _ ht)).const_mul _)
    (h.mono fun _ hi => hi.ea _ f p ht)

lemma into_trans (r : Recode (Ent.frame s) F) (k : ∀ i, Recode F (K i)) :
    into U (fun i => r.trans (k i)) = r.trans (into U k) := by
  refine Recode.ext rfl (fun _ => HEq.rfl) ?_ ?_ <;> simp [Recode.trans, into, seq_total]

end

lemma Relays.ultra [Free U] [ResetAPI]
    {T : ι → Scene ν F} {p : G.Patch U} {a : ∀ i, p i → Arrow S (T i)}
    (h : ∀ i hi, Relays (a i hi))
    {b : Arrow S (scene U T)} (hb : ALim p a b) :
    Relays b where
  gen r c hc := by
    let W := Aux.X U (fun i => (T i).st.toBare)
    apply AnchorLaws.in_subweb (W := W) (R := fun A => tightSet (W A))
    refine AnchorLaws.change_recode (into_trans r (fun i => (T i).r)) HEq.rfl ?_
    refine laws_into trivial _ (fun i A t => aGen p a (c A t) i) ?_
      (fun A t h => hb.gen (hc.center A h))
    filter_upwards [p.often] with i hi
    simp only [aGen, dite_eq_left hi]
    exact (h i hi).gen r c hc
  loc v _ r c hc := by
    refine AnchorLaws.change_recode (into_trans r (fun i => (T i).r)) HEq.rfl ?_
    refine laws_into trivial _ (fun i A t => aLoc p a v (c A t) i) ?_
      (fun A t h => hb.loc v (hc.center A h))
    filter_upwards [p.often] with i hi
    simp only [aLoc, dite_eq_left hi]
    exact (h i hi).loc v r c hc

end

namespace Fog
open Web Dup

section
variable {W : Web F} {A B : Reg s} (r : Recode (frame s) F)

lemma defect_inject {D : F} (g : Gate (A ×ₑ B) (A ×ₑ B))
    (x : W (D ▣ r A)) (y : W (r B)) :
    defect r g (inject W x) (inject W y) = defect r g x y := by
  rw [defect, ← (inject W).ten, ← (inject W).act, (inject W).dist]; rfl

lemma defect_pad {D : F} (g : Gate (A ×ₑ B) (A ×ₑ B))
    (E : F) (x : W (D ▣ r A)) (y : W (r B)) :
    defect r g ((F.assoc E D _)⁻¹ᵍ ▷ᵍ (0 ⊗ᵍ x)) y = defect r g x y := by
  let q := (F.assoc E _ _)⁻¹ᵍ ≫ᵍ (F.assoc E D (r A))⁻¹ᵍ ⊠ᵍ F.id (r B)
  have h : q ≫ᵍ extra r g = F.id E ⊠ᵍ extra r g ≫ᵍ q := by
    chase_gate [q, extra]
    intro _ _ _ _ _
    generalize (F.eval (joint r g) _) _ = z
    obtain ⟨⟨_, _⟩, rfl⟩ := F.pack.surjective z
    simp
  have i : q ▷ᵍ (0 ⊗ᵍ (x ⊗ᵍ y)) = ((F.assoc E D _)⁻¹ᵍ ▷ᵍ (0 ⊗ᵍ x)) ⊗ᵍ y := by
    simp [q]
  rw [defect, ← i, ← act_seq, h, W.act_seq _ q, act_par, act_id, dist_act, dist_ten_l]; rfl

lemma laws {c : ∀ A : Reg s, ℝ → W (r A)} (h : AnchorLaws r c (fun _ => True)) :
    AnchorLaws r (fun A t => inject W (c A t)) (fun _ => True) where
  zero _ := by rw [h.zero, (inject W).zero]
  speed _ _ _ ht hu := by rw [(inject W).dist, h.speed _ ht hu]
  center _ _ ht := ((inject W).center _).mpr (h.center _ ht)
  act g _ ht := by rw [← (inject W).act, h.act g ht]
  ten _ _ _ ht := by rw [← (inject W).ten, ← (inject W).act, h.ten _ _ ht]
  control f _ _ ht hu htu := by
    rw [← (inject W).ten, ← (inject W).act, h.control f ht hu htu]
  ea {A B C D} x f p t ht := by
    obtain ⟨E, y, hy⟩ := one x
    have e : (0 : web W E) ⊗ᵍ x = inject W (F.swap _ _ ▷ᵍ y) := by
      rw [(inject W).act, hy.realize, act_swap]
    rw [← defect_pad _ _ E x, ← defect_pad _ _ E x, e, ← (inject W).act,
      defect_inject, defect_inject]
    exact h.ea _ f p ht

end

lemma normal [Rich F] {W : Web F} [Lat W] {A : F} {x : W A} (hx : Normal x) :
    Normal (inject W x) := by
  rw [normal_iff, (inject W).size_map, ← (inject W).zero]
  intro t; rw [inject_law.call]; exact hx t

lemma inject_pow {W : Web F} {A : F} (x : W A) (n : ℕ) :
    inject W (powPt x n) = powPt (inject W x) n := by
  induction n <;> simp [powPt_zero, powPt_succ, (inject W).ten, *]

variable [ResetAPI] (T : Scene ν F) [Rich T.st.F]

abbrev scene : Scene ν F where
  st := (Dup.stage T.st).reset
  r := T.r
  f := T.f

def link (W : Web T.st.F) : Link T (scene T) W (web W) where
  pt x := inject W x
  zero _ := (inject W).zero _
  center := ((inject W).center _).mpr
  metric _ _ := (inject W).dist ..
  act _ _ := (inject W).act ..
  ten _ _ := ((inject W).act ..).trans (congrArg _ ((inject W).ten ..))

def arrow : Arrow T (scene T) where
  gen := link T _
  loc _ := link T _
  solar _ _ := (R_inject ..).symm
  height _ := ((Dup.stage _).reset_le _).trans_eq (height_inject ..)

lemma relays : Relays (arrow T) where
  gen _ _ h := laws _ h
  loc _ _ _ _ h := laws _ h

lemma sync_link {W : Web T.st.F} (n) : (link T W).Sync n where
  gate _ := (inject W).act ..
  part _ := (inject W).act ..

lemma sync (n) : (arrow T).Sync n :=
  ⟨sync_link .., fun _ => sync_link ..⟩

lemma white {a : Arrow S T} (ha : a.White) : (a.trans (arrow T)).White where
  sync n := (ha.sync n).trans (sync T n)
  robust := Stage.reset_robust _
  normal hx := normal (ha.normal hx)
  root A k hk := by
    obtain ⟨B, g, h⟩ := ha.root A k hk
    refine ⟨B, g, fun x hx => ?_⟩
    obtain ⟨y, c, n, hy⟩ := h x hx
    refine ⟨inject T.st.X y, ((inject _).center _).mpr c, normal n, ?_⟩
    change g ▷ᵍ powPt (inject T.st.X y) k = inject T.st.X (a.gen.pt x)
    rw [← inject_pow, ← (inject _).act, hy]

end Fog

end Gaussian
end OAI.NumberTheory.BSD.RADCOM.C02
