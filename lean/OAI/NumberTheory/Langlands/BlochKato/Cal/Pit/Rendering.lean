module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Onstage

/-!
# Rendering at spots

Passage to the limit with camera reps.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant Topology


variable {μ : Mission} {K : Keyboard μ}
  {I : Type} {p : Run I} {m n k : ℕ}

/-- Actual emitted color on an arch snap tone. -/
def Glyph.archive (G : Glyph μ m n) (k) (t : Tone μ) :=
  (G.arch t.1.toAdd t.2.val).map (fun z => μ.D.active (paint μ.D k z))

lemma Glyph.cast_archive (G : Glyph μ m n) (g : Point μ k) :
    (G.castAt g).map (actual _ _) = G.archive k g.2 :=
  Matrix.ext fun i j => congrArg μ.D.active (G.ink_eq g i j)

structure Heard (p : Run I) (t : I → Tone μ) (x : ℝ) (l : μ.C.base.G) : Prop where
  pitch : Tendsto (fun i => (t i).1.toAdd) p.f (𝓝 x)
  timbre (r : Face μ) (s : Turn) (a b) :
    Tendsto (fun i => (wash μ r).T (s.flip (t i).2.val) a b)
      p.f (𝓝 ((wash μ r).T (s.flip l) a b))

namespace Heard

variable {t : I → Tone μ} {x : ℝ} {l : μ.C.base.G}

lemma motif (h : Heard p t x l) (G : Glyph μ m n) (a b) :
    Tendsto (fun i => G.motif (t i).2.val a b) p.f (𝓝 (G.motif l a b)) := by
  simp only [Glyph.motif,Pin.cut_apply]
  cases G.p.pin a b
  · exact tendsto_const_nhds
  · exact h.timbre ..

lemma render (h : Heard p t x l) (G : Glyph μ m n) :
    Tendsto (fun i => G.archive (p.k i) (t i)) p.f (𝓝 (G.arch x l)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  exact (bright μ.D).limit
    (((h.pitch.const_mul G.slope).rexp.ofReal).mul (h.motif G a b))

lemma of_tendsto
    (hx : Tendsto (fun i => (t i).1.toAdd) p.f (𝓝 x))
    (hl : Tendsto (fun i => (t i).2.val) p.f (𝓝 l)) :
    Heard p t x l where
  pitch := hx
  timbre r s a b := by
    have u : Tendsto (fun i => s.flip (t i).2.val) p.f (𝓝 (s.flip l)) := by
      cases s
      · exact hl
      · exact hl.inv
    exact tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (((Glyph.swatch_cont μ r).tendsto _).comp u) a) b

lemma rub {g h : ∀ i, Point μ (p.k i)}
    (d : Heard p (fun i => (h i).2) x l)
    (r : ∀ᶠ i in p.f, Rubbing (g i) (h i)) :
    Heard p (fun i => (g i).2) x l where
  pitch := d.pitch.congr_dist
    ((p.n_pull.mpr smudge_n).lower (r.mono fun _ a => ⟨dist_nonneg,by
      rw [dist_comm]; exact a.pitch⟩)).limit
  timbre _ _ _ _ := (d.timbre ..).congr_dist
    ((p.n_pull.mpr smudge_n).lower (r.mono fun _ a => ⟨dist_nonneg,by
      rw [dist_comm,dist_eq_norm]; exact a.motif ..⟩)).limit

lemma listen {b : ℤ} {w : ∀ i, Step μ (p.k i)}
    (hx : Tendsto (fun i => slide μ b (w i)) p.f (𝓝 x))
    (hl : Tendsto (fun i => (μ.C.blur (p.k i) (w i)).2⁻¹) p.f (𝓝 l))
    (m : ∀ᶠ i in p.f, Masked μ (w i)) :
    Heard p (fun i => (read μ b (w i)).2) x l :=
  of_tendsto hx (hl.congr' (m.mono fun _ h => (read_timbre h b).symm))

lemma listen_zero {w : ∀ i, Step μ (p.k i)} {z : TimeGroup μ.C.base.G}
    (h : Tendsto (fun i => μ.C.blur (p.k i) (w i)) p.f (𝓝 z))
    (m : ∀ᶠ i in p.f, Masked μ (w i)) :
    Heard p (fun i => (read μ 0 (w i)).2) (-z.1.toAdd) z.2⁻¹ := by
  refine listen ?_ (continuous_snd.continuousAt.tendsto.comp h).inv m
  simp only [slide,Int.cast_zero,zero_mul,add_zero]
  have e : Continuous (fun w : TimeGroup μ.C.base.G => w.1.toAdd) := by fun_prop
  exact ((e.tendsto _).comp h).neg

end Heard

lemma sign_word (μ : Mission) (q : Request μ) (a : μ.C.A k) :
    (sign μ q).unbiased a = q.word a := by
  rcases q with ⟨f,r,j⟩
  cases f <;>
    simp only [sign,pulse,brush,chirp,Glyph.unbiased,cast_shift,wash]
  case scalar => erw [Pin.scalar_cut]; rfl
  case op => erw [Pin.op_cut]; rfl
  case row => rfl

lemma sign_arch (μ : Mission) (q : Request μ) (z : TimeGroup μ.C.base.G) :
    (sign μ q).arch (-z.1.toAdd) z.2⁻¹ = q.arch z := by
  rcases q with ⟨f,r,j⟩
  cases f <;>
    simp only [sign,pulse,brush,chirp,Glyph.arch,Glyph.slope,cast_shift,
      Glyph.motif,wash,Accent.arch,Pattern.glow,Turn.sign,
      Turn.flip,Reel.Tint.U,Reel.Tint.rep]
  case scalar =>
    erw [Pin.scalar_cut]
    simp [aura]
    rfl
  case' op =>
    erw [Pin.op_cut, ← rs,opPin_smul,smul_smul]
  case' row =>
    erw [Pin.row_cut, ← rs,rowPin_smul,smul_smul]
  all_goals
    rw [aura, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    simp only [Int.cast_neg,Prod.fst_inv,toAdd_inv]
    ring
where
  rs {n} (x : ℝ) (A : Tabloid n ℂ) :
    (x : ℂ) • A = x • A := by simp

/-- At a leg, provided fee for actually witnessed camera cell. -/
lemma Bank.display (B : Bank K) (H : Hoop K)
    (c : ∀ i, (H.band (p.k i)).Cell)
    {w : ∀ i, Step μ (p.k i)} {z : TimeGroup μ.C.base.G}
    (h : Tendsto (fun i => μ.C.blur (p.k i) (w i)) p.f (𝓝 z))
    (m : ∀ᶠ i in p.f, Masked μ (w i))
    (r : ∀ᶠ i in p.f, Rubbing (H.snap.point _ (c i)) (read μ 0 (w i)))
    (q : Request μ) {d d' : Fogs μ.g p} (s : Scene d d')
    (e : Awake K.toKit (toLong p) (B.actor (inlet μ q)) (B.actor (exitTag μ q)) d
      (fun i => play (H.ink (sign μ q) _ (c i)))) :
    ∃ A, B.manuscript.Pluck d (toLong p) (inlet μ q) (exitTag μ q)
      (fun i => q.word (μ.C.record _ (w i))) A ∧ Tendsto A p.f (𝓝 (q.arch z)) := by
  have l : tiny p ≤ toLong p := fun _ a => vanishing_long (small_vanishing a)
  have a := ((Heard.listen_zero h m).rub r).render (sign μ q)
  rw [sign_arch] at a
  refine ⟨_,(B.pluck s (ahead μ q) l (H.present _ p c) e).congr ?_
    (.of_forall fun _ => (sign μ q).cast_archive _), a⟩
  filter_upwards [m, r] with i t u
  change ((sign μ q).mark (H.snap.point _ (c i))).map (bib _ _) = _
  rw [Glyph.mark_stamp _ u.stamp, Glyph.mark_unbiased _ (g := read μ 0 (w i)) rfl,
    read_sealant t, sign_word]


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
