module
public import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Relays
public import OAI.NumberTheory.HeckeWeil.G.Install

/-!
# Anchor persistence for repetition arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Gaussian

open OAI.NumberTheory.HeckeWeil AR Ent G

open Web Scene

/-!
Replication sends a register `r A` to its tensor power.
Compare these registers to `r (ρ A)`, with ρ the same powering recode
on entropy labels. Shears and controls on the latter for the product
values and product permutations match the repeated joints.
-/

namespace Clones

variable {s : Scale} {F : Frame} {A B C : Reg s}

abbrev PairGate (A B : Reg s) := Gate (A ×ₑ B) (A ×ₑ B)

abbrev Perm (B C : Reg s) := ∀ i, B i → (C i ≃ C i)

abbrev ctrl (f : Value A B) (p : Perm B C) : PairGate A C :=
  Gate.ctrl fun i x => p i (f i x)

def Controls (ρ : Recode (frame s) (frame s)) : Prop :=
  ∀ {A B C} (f : Value A B) (p : Perm B C),
    ∃ (f' : Value (ρ A) (ρ B)) (p' : Perm (ρ B) (ρ C)),
      joint ρ (Gate.shear f) = (Gate.shear f').up ∧
      joint ρ (ctrl f p) = (ctrl f' p').up

lemma controls_nil : Controls (Recode.nil (frame s)) := by
  intro A B C f p
  exact ⟨fun _ _ => (), fun _ _ => .refl _, rfl, rfl⟩

lemma controls_refl : Controls (Recode.refl (frame s)) :=
  fun f p => ⟨f, p, rfl, rfl⟩

variable {ρ : Recode (frame s) (frame s)}

lemma joint_cons (g : PairGate A B) :
    joint ρ.cons g =
      (frame s).shuffle _ _ _ _ ≫ᵍ g.up ⊠ᵍ joint ρ g ≫ᵍ (frame s).shuffle _ _ _ _ := rfl

lemma Controls.cons (h : Controls ρ) : Controls ρ.cons := by
  intro A B C f p
  obtain ⟨f', p', hf, hp⟩ := h f p
  refine ⟨fun i x => (f i x.1, f' i x.2),
    fun i y => (p i y.1).prodCongr (p' i y.2), ?_, ?_⟩
  · rw [joint_cons, hf]; rfl
  · rw [joint_cons, hp]; rfl

variable {r : Recode (frame s) F} {W : Web F}

/-- Comparison of two label recodings with aligned anchor points. -/
structure Align (r r' : Recode (frame s) F)
    (c : ∀ A : Reg s, W (r A)) (d : ∀ A : Reg s, W (r' A)) where
  e (A : Reg s) : r A ⟶ᵍ r' A
  act {A B : Reg s} (g : (frame s).Gate A B) :
    r.map g ≫ᵍ e B = e A ≫ᵍ r'.map g
  zip (A B : Reg s) :
    r.zip A B ≫ᵍ e _ = e A ⊠ᵍ e B ≫ᵍ r'.zip A B
  matchPt (A : Reg s) : e A ▷ᵍ c A = d A

open OAI.NumberTheory.HeckeWeil.G.Frame hiding Gate Reg

namespace Gates

variable {A B C D E G : F}

def Sq (s : A ⟶ᵍ B) (t : C ⟶ᵍ D) (f : A ⟶ᵍ C) (g : B ⟶ᵍ D) : Prop :=
  f ≫ᵍ t = s ≫ᵍ g

variable {s : A ⟶ᵍ B} {t : C ⟶ᵍ D} {f : A ⟶ᵍ C} {g : B ⟶ᵍ D}

lemma Sq.seq {u : E ⟶ᵍ G} {k : C ⟶ᵍ E} {l : D ⟶ᵍ G}
    (h : Sq s t f g) (h' : Sq t u k l) :
    Sq s u (f ≫ᵍ k) (g ≫ᵍ l) := by
  unfold Sq at *
  rw [seq_seq, h', ← seq_seq, h, seq_seq]

lemma Sq.inv (h : Sq s t f g) : Sq t s f⁻¹ᵍ g⁻¹ᵍ := by
  unfold Sq at *
  rw [← seq_eq_iff_inv', seq_seq, ← h, ← seq_seq, inv_seq_self, id_seq]

lemma Sq.trans {s' : B ⟶ᵍ E} {t' : D ⟶ᵍ G} {k : E ⟶ᵍ G}
    (h : Sq s t f g) (h' : Sq s' t' g k) :
    Sq (s ≫ᵍ s') (t ≫ᵍ t') f k := by
  unfold Sq at *
  rw [← seq_seq, h, seq_seq, h', seq_seq]

variable {H I : F}

lemma Sq.par {u : E ⟶ᵍ G} {v : H ⟶ᵍ I} {k : E ⟶ᵍ H} {l : G ⟶ᵍ I}
    (h : Sq s t f g) (h' : Sq u v k l) :
    Sq (s ⊠ᵍ u) (t ⊠ᵍ v) (f ⊠ᵍ k) (g ⊠ᵍ l) := by
  unfold Sq at *
  rw [← par_seq, h, h', par_seq]

lemma refl (f : A ⟶ᵍ C) : Sq (F.id A) (F.id C) f f := by simp [Sq]

lemma assoc (s : A ⟶ᵍ B) (t : C ⟶ᵍ D) (u : E ⟶ᵍ G) :
    Sq ((s ⊠ᵍ t) ⊠ᵍ u) (s ⊠ᵍ t ⊠ᵍ u) (F.assoc ..) (F.assoc ..) := by
  unfold Sq
  chase_gate

lemma shuffle (s : A ⟶ᵍ B) (t : C ⟶ᵍ D) (u : E ⟶ᵍ G) (v : H ⟶ᵍ I) :
    Sq ((s ⊠ᵍ t) ⊠ᵍ u ⊠ᵍ v) ((s ⊠ᵍ u) ⊠ᵍ t ⊠ᵍ v) (F.shuffle ..) (F.shuffle ..) := by
  unfold Sq
  chase_gate

end Gates
open Gates

section
variable {r' : Recode (frame s) F}
  {c : ∀ A : Reg s, W (r A)} {d : ∀ A : Reg s, W (r' A)}
  (a : Align r r' c d)

lemma Align.square (g : PairGate A B) :
    Sq (a.e A ⊠ᵍ a.e B) (a.e A ⊠ᵍ a.e B) (joint r g) (joint r' g) := by
  have h : Sq .. := a.zip A B
  exact h.seq (Sq.seq (a.act _) h.inv)

lemma Align.extra_sq (D : F) (g : PairGate A B) :
    Sq ((F.id D ⊠ᵍ a.e A) ⊠ᵍ a.e B) ((F.id D ⊠ᵍ a.e A) ⊠ᵍ a.e B)
      (extra r g) (extra r' g) := by
  have e := Gates.assoc (F.id D) (a.e A) (a.e B)
  exact e.seq (((refl _).par (a.square g)).seq e.inv)

lemma Align.dist_eq (g : PairGate A B) {D : F} (x : W (D ▣ r A)) :
    defect r g x (c B) =
      defect r' g ((F.id D ⊠ᵍ a.e A) ▷ᵍ x) (d B) := by
  have h := a.extra_sq D g
  unfold Sq at h
  rw [← a.matchPt, defect, defect, ← act_par, ← act_seq, ← h, act_seq, dist_act]

end

variable {k : Recode F F}

lemma defect_label (g : PairGate A B) {g' : PairGate (ρ A) (ρ B)} (h : joint ρ g = g'.up)
    {D : F} (x : W (D ▣ r (ρ A))) (y : W (r (ρ B))) :
    defect (ρ.trans r) g x y = defect r g' x y := by
  rw [defect, extra, joint_trans, h]; rfl

lemma cons_zip_right (r : Recode (frame s) F) (k : Recode F F) (A B : Reg s) :
    (r.trans k.cons).zip A B =
      F.shuffle _ _ _ _ ≫ᵍ r.zip A B ⊠ᵍ (r.trans k).zip A B := by
  simp only [Recode.trans_zip, Recode.cons, seq_seq, ← par_seq, id_seq]
  rfl

-- After comparison register c A ▣ r (ρ A) --ZIP_r--> r (A ▣ ρ A).
lemma cons_zip_left {E : Frame} (r : Recode E F) (ρ : Recode E E) (A B : E) :
    Sq (r.zip A (ρ A) ⊠ᵍ r.zip B (ρ B)) (r.zip _ _)
      (F.shuffle _ _ _ _ ≫ᵍ r.zip A B ⊠ᵍ (ρ.trans r).zip A B)
      ((ρ.cons.trans r).zip A B) := by
  unfold Sq
  simp only [Recode.trans_zip, Recode.cons]
  rw [r.map_seq, ← seq_seq (r.zip A (ρ A) ⊠ᵍ _)]
  symm
  rw [← seq_seq, seq_seq (r.zip _ _ ⊠ᵍ _), r.zip_shuffle]
  rw [seq_seq, seq_seq, r.zip_par, r.map_id]
  rw [← seq_seq (r.zip _ _ ⊠ᵍ _), ← par_seq, seq_id, ← seq_seq]

variable {c : ∀ A : Reg s, ℝ → W (r A)}

abbrev PAlign (c : ∀ A : Reg s, ℝ → W (r A)) (t : ℝ)
    (k : Recode F F) (ρ : Recode (frame s) (frame s))
    (y : ∀ A : Reg s, W (k (r A))) :=
  Align (r.trans k) (ρ.trans r) y (fun A => c (ρ A) t)

def consAlign (h : AnchorLaws r c (fun _ => True)) {t : ℝ}
    {y : ∀ A : Reg s, W (k (r A))}
    (a : PAlign c t k ρ y) :
    PAlign c t k.cons ρ.cons (fun A => c A t ⊗ᵍ y A) where
  e A := F.id _ ⊠ᵍ a.e A ≫ᵍ r.zip A (ρ A)
  act {A B} g := by
    have e := (refl (r.map g)).par (show Sq .. from a.act g)
    exact e.trans ((r.zip_par g (ρ.map g)).symm)
  zip A B := by
    rw [cons_zip_right, par_seq]
    have e := Gates.shuffle (F.id (r A)) (a.e A) (F.id (r B)) (a.e B)
    rw [Frame.par_id] at e
    exact (e.seq ((refl _).par (a.zip A B))).trans (cons_zip_left r ρ A B)
  matchPt A := by
    rw [act_seq, act_par, act_id, a.matchPt, h.ten _ _ trivial]

def nilAlign (h : AnchorLaws r c (fun _ => True)) (t : ℝ) :
    PAlign c t (.nil _) (.nil _) (fun _ => 0) where
  e _ := r.start
  act g := by
    simp [Recode.trans_map, Recode.nil, r.map_id]
    exact (id_seq r.start).trans (seq_id r.start).symm
  zip A B := by
    -- gates with target singleton
    apply F.faithful
    intro ω z
    apply (F.eval r.start ω).symm.injective
    exact Subsingleton.elim ..
  matchPt A := by
    rw [act_zero]
    have e := h.speed (Reg.unit s) (t := 0) (u := t) trivial trivial
    rw [h.zero, Reg.rate_unit, zero_mul, sq_eq_zero_iff, dist_eq_zero] at e
    exact e

def reflAlign (c : ∀ A : Reg s, ℝ → W (r A)) (t : ℝ) :
    PAlign c t (.refl _) (.refl _) (fun A => c A t) where
  e _ := F.id _
  act g := by simp [Recode.trans_map, Recode.refl]
  zip A B := by simp [Recode.trans_zip, Recode.refl, r.map_id]
  matchPt _ := W.act_id _

lemma controls_pow (n : ℕ) : Controls (powRecode (frame s) n) := by
  induction n with
  | zero => exact controls_nil
  | succ n ih => exact ih.cons

lemma powAlign (h : AnchorLaws r c (fun _ => True)) (t : ℝ) (n : ℕ) :
    Nonempty (PAlign c t (powRecode F n) (powRecode _ n)
      (fun A => powPt (c A t) n)) := by
  induction n with
  | zero => exact ⟨nilAlign h t⟩
  | succ n ih => exact ih.elim (fun a => ⟨consAlign h a⟩)

lemma defect_scaled {d : ℝ} (g : PairGate A B) {D : F}
    (x : W.scaled d (D ▣ r A)) (y : W.scaled d (r B)) :
    defect r g x y = Rescale.factor d * defect r g x.val y.val := rfl

lemma laws [CompleteCat W] (h : AnchorLaws r c (fun _ => True)) {d : ℝ}
    (e : CEmb W (W.scaled d) k) (hc : Controls ρ)
    (ha : ∀ t, Nonempty (PAlign c t k ρ (fun A => (e.pt (c A t)).val))) :
    AnchorLaws (r.trans k) (fun A t => e.pt (c A t)) (fun _ => True) := by
  apply laws_of_emb e h
  intro A B C D x f p t
  obtain ⟨a⟩ := ha t
  obtain ⟨f', p', hf, hp⟩ := hc f p
  rw [defect_scaled, defect_scaled, a.dist_eq, a.dist_eq]
  rw [defect_label _ hp, defect_label _ hf, mul_left_comm (16 : ℝ)]
  exact mul_le_mul_of_nonneg_left (h.ea _ f' p' trivial) (Rescale.factor_pos d).le

lemma repeat_relays (W : Web F) [CompleteCat W] (n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : c ^ 2 * n = 1) : EmbRelays (repeatEmb W n hc h) := by
  intro _ _ _ ha
  exact laws ha _ (controls_pow n) (fun t => powAlign ha t n)

lemma twice_relays (W : Web F) [CompleteCat W] : EmbRelays (Double.embed W) := by
  intro _ _ _ ha
  exact laws ha _ controls_refl.cons (fun t => ⟨consAlign ha (reflAlign _ t)⟩)

end Clones

open Clones

variable {P : Type} {ν : P → ℝ} [RescaleAPI.{1}]

lemma stepRepeat_relays (T : Stage ν) (n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : c ^ 2 * n = 1) : StepRelays (repeatStep T n hc h) :=
  ⟨repeat_relays _ _ hc h, fun _ => repeat_relays _ _ hc h⟩

lemma replication_relays (T : Stage ν) {n : ℕ} (hn : 0 < n) :
    StepRelays (T.replication hn) :=
  by unfold Stage.replication; apply stepRepeat_relays

lemma double_relays (T : Stage ν) : StepRelays (Double.step T) :=
  ⟨twice_relays _, fun _ => twice_relays _⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Gaussian
