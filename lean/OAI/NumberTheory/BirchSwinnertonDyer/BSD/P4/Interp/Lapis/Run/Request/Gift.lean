module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis.Run.Requests

/-!
# Peak sections with local twisting

Given a request, makes the BG section/tail with or without multiplying
by a bounded holomorphic function on the launch exploration region.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis

open DivTable Propagation Scene PowerSeries
open Filter Metric
open Real (exp)
open scoped Classical

variable {T : Tower} {S : DivTable T} {n : ℕ+}
  {C : Scene T} {M : C.Mark S} {σ : Emb} {L : Link T C.τ σ}
  {D : Stadium M} {hs : L.Sync S}

namespace Run.Request

variable {r : Run D hs n} {a : S.Index n} {j : r.Ticket a} (p : r.Request a j)

def datum (f : C.D → ℂ) (b : S.Index n) :=
  ∑ l : r.Paths p.G b, p.θ ⟨b, l⟩ * r.jets p.G f ⟨b, l⟩

def head (f : C.D → ℂ) :=
  piece σ (p.datum f) 0 (r.d-r.manual.b) r.d

def tail (f : C.D → ℂ) :=
  piece σ (p.datum f) (r.d-r.manual.b) (r.d+r.m) (2*r.d)

def peak := p.head 1

lemma datum_one (b : S.Index n) :
    p.datum 1 b = ∑ l : r.Paths p.G b, p.θ ⟨b, l⟩ :=
  Finset.sum_congr rfl fun l _ => by
    rw [show r.jets p.G 1 ⟨b, l⟩ = 1 from r.spin_one b, mul_one]

lemma head_zero : p.head 0 = 0 := by
  have h : p.datum 0 = 0 := by
    funext b
    exact Finset.sum_eq_zero fun l _ => by
      rw [show r.jets p.G 0 ⟨b, l⟩ = 0 from r.spin_zero b, mul_zero]
  rw [head, h, piece_zero]

lemma peak_low (b : S.Index n) :
    Agree (b.mult*r.prefixLen) (b.read S σ p.peak)
      (if b = a then X^j.val else 0) := by
  have := r.mid
  have := r.late
  have := r.manual.big
  unfold peak head
  refine (piece_short σ _ (by unfold prefixLen; omega) (by omega) b).trans ?_
  rw [p.datum_one]
  refine ((Agree.sum fun l => p.low ⟨b, l⟩).mul_left _).trans ?_
  suffices (wrap σ b * ∑ l : r.Paths p.G b, r.seed p.G (r.origin p.hits) j.val ⟨b, l⟩) =
      (if b = a then X^j.val else 0) from this ▸ Agree.refl _
  split_ifs with e
  · subst b
    let l₀ : r.Paths p.G a := (r.origin p.hits).2
    rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _)]
    · change _ * r.seed p.G _ j.val (r.origin p.hits) = _
      rw [seed, Pi.single_eq_same, ← mul_assoc]
      exact congrArg (· * X^j.val) (wrap_peel σ a) |>.trans (one_mul _)
    · intro l _ h
      rw [seed, Pi.single_eq_of_ne]
      exact fun he => h (sigma_mk_injective he)
  · rw [Finset.sum_eq_zero, mul_zero]
    intro l _
    rw [seed, Pi.single_eq_of_ne (fun h => e (congrArg Sigma.fst h))]

variable {V : ℝ} {f : C.D → ℂ}

lemma tr_launch (hf : C.Bobbin r.R V f) {i} (z : S.Mon n i → ℂ) :
    (tr (p.datum f * readings σ z)).coeff r.N =
      r.asks p.G p.θ (r.jets p.G (f * (p.G.form hs z).t)) := by
  rw [coeff_tr, asks, pair, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.mul_apply, datum, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : r.jets p.G (f * (p.G.form hs z).t) ⟨b, l⟩ =
      r.jets p.G f ⟨b, l⟩ * readings σ z b := by
    refine (r.spin_mul b
      (r.path_bob l.prop.1 b hf _ (disk_zero M))
      (r.path_form p.G l.val b z _ (disk_zero M))).trans ?_
    rw [r.path_reads l.prop.2]
    rfl
  rw [h, mul_assoc]
  rfl

lemma cost_head (hf : C.Bobbin r.R V f) :
    ‖p.head f‖ ≤ exp (V+11*r.B) := by
  have := r.late
  have := r.mid
  refine piece_bound _ _ _ _ _ (Real.exp_pos _).le ?_
  intro g q _ hq
  obtain ⟨z, hz, e⟩ := r.manual.test (d:=2*r.d)
    (show q ≤ r.d+r.m by omega) (by omega) g
  rw [e]
  change ‖coeff r.N _‖ ≤ _
  rw [p.tr_launch hf, show V+11*r.B = (V+3*r.B) + 8*r.B by ring]
  refine p.bound _ ?_
  rintro ⟨b, l⟩ k hk
  refine (r.spin_bound
    ((r.path_bob l.prop.1 b hf).mul (r.path_form p.G l.val b z))
    (H:=V+2*r.B) ?_ b k hk).trans (Real.exp_le_exp.mpr (by linarith))
  intro x hx
  rw [norm_mul]
  exact product_bound (hf.bound _ (r.path_mem l.prop.1 b hx))
    (r.path_cost _ _ _ (.inr (.inr rfl)) _ (hz.trans r.recipeCost) _ hx)
    (norm_nonneg _) (by linarith)

def twist {i} (f : C.D → ℂ) (φ : Form C S i) : Form C S i where
  f := f * φ.f
  t := f * φ.t
  glue x h h' := by simp [φ.glue x h h', mul_left_comm]

lemma cost_tail (hf : C.Bobbin r.R V f) :
    ‖p.tail f‖ ≤ exp (V+9*r.B-r.loss) := by
  have := r.late
  have := r.mid
  refine piece_bound _ _ _ _ _ (Real.exp_pos _).le ?_
  intro g q hq hq'
  obtain ⟨z, hz, e⟩ := r.manual.test (d:=2*r.m) hq'.le (by omega) g
  rw [e]
  change ‖coeff r.N _‖ ≤ _
  rw [p.tr_launch hf, show V+9*r.B = (V+2*r.B) + 7*r.B by ring]
  refine p.gain (φ:=twist f (p.G.form hs z)) ?_ ?_
  · have h := p.G.local_form hs z r.R
    exact ⟨fun hu x hx hy hs => (hf.an hu x hx hy).mul (h.anf hu x hx hy hs),
      fun hu x hx hy hs => (hf.an hu x hx hy).mul (h.ant hu x hx hy hs)⟩
  intro y hy h
  rw [twist]
  dsimp
  rw [norm_mul]
  refine product_bound (hf.bound y hy) ?_ (norm_nonneg _) le_rfl
  exact (r.amp (.inr (.inl rfl)) _ _ y h).trans
    (product_bound le_rfl (hz.trans r.recipeCost) (norm_nonneg _) (by linarith))

lemma writing (f : C.D → ℂ) (b : S.Index n) :
    Agree (b.mult*(r.d+r.m))
      (b.read S σ (p.head f) + b.read S σ (p.tail f))
      (wrap σ b * p.datum f b) := by
  have := r.mid
  have := r.late
  have := r.manual.big
  exact piece_tail σ _ (by omega) (by omega) b

variable (G : Ride C L n)

def Fits (_p : r.Request a j) (c f : C.D → ℂ) : Prop :=
  ∀ k : C.Word, k.length ≤ r.R+r.R → (G.move k).Hits M a →
    Set.EqOn (f ∘ C.act k) c (C.explore r.R)

lemma branch {c} (fit : p.Fits G c f) (l : C.Word) (hl : l.length ≤ r.R)
    {b : S.Index n} (hb : (G.move l).Hits M b) (k : r.Paths p.G b) :
    r.jets p.G c ⟨b, k⟩ = r.spin b (f ∘ r.path l b) := by
  obtain ⟨t, ht, h₁, h₂⟩ := D.reversible.rewind k.val
  have he : (G.move (l ++ t)).Hits M a := by
    simp only [Ride.Hits, Ride.move, Function.comp_apply, C.act_append]
    change (G.move l).g (C.act t (M.d a.base 0)) = _
    rw [(G.move l).unique _ hb k.prop.2]
    change p.G.g (C.act k.val (C.act t (M.d a.base 0))) = _
    rw [h₁]
    exact p.hits
  refine r.spin_eq _ (fun x hx => ?_)
  specialize fit (l ++ t)
    (by rw [List.length_append, Nat.cast_add, ht]; exact add_le_add hl k.prop.1)
    he (r.path_mem k.prop.1 b hx)
  rw [Function.comp_apply, C.act_append, path, Function.comp_apply, h₂] at fit
  exact fit.symm

lemma writes_twist {c} (fit : p.Fits G c f) (l : C.Word) (hl : l.length ≤ r.R)
    {b : S.Index n} (hb : (G.move l).Hits M b) :
    Agree (b.mult*(r.d+r.m))
      (b.read S σ (p.head c) + b.read S σ (p.tail c))
      (r.spin b (f ∘ r.path l b) * (b.read S σ p.peak + b.read S σ (p.tail 1))) := by
  refine (p.writing c b).trans (Agree.trans ?_ ((p.writing 1 b).symm.mul_left _))
  rw [show p.datum c b = p.datum 1 b * r.spin b (f ∘ r.path l b) by
    rw [p.datum_one, Finset.sum_mul]
    simp only [datum, p.branch G fit l hl hb]]
  rw [← mul_assoc, mul_comm _ (r.spin _ _)]
  exact Agree.refl _

def report (c f : C.D → ℂ) := (G.form hs p.peak).error (G.form hs (p.head c)) f

variable {c : C.D → ℂ}

lemma hears (fit : p.Fits G c f)
    (hc : C.Bobbin r.R V c) (hf : C.Bobbin r.R V f)
    (l : C.Word) (hl : l.length ≤ r.R)
    {b : S.Index n} (hb : (G.move l).Hits M b) :
    Sound M.disk (b.mult*(r.d+r.m)) (exp (V+11*r.B-r.loss))
      ((p.report G c f).t ∘ r.path l b) := by
  let g := f ∘ r.path l b
  let print {i} (z : S.Mon n i → ℂ) := (G.form hs z).t ∘ r.path l b
  have han := r.path_bob hl b hf
  have an {i} (z : S.Mon n i → ℂ) : AnalyticOnNhd ℂ (print z) M.disk :=
    r.path_form G l b z
  change Sound _ _ _ (print (p.head c) - g * print p.peak)
  have h1 : C.Bobbin r.R 0 1 := .one le_rfl
  have hd : Degree r.d r.m (2*r.d) := .inr (.inr rfl)
  refine ⟨g * print (p.tail 1) - print (p.tail c),
    (han.mul (an _)).sub (an _), fun x hx => ?_, ?_⟩
  · refine (norm_sub_le ..).trans (both (A:=V+10*r.B-r.loss) ?_
      (r.path_cost _ _ _ hd _ (p.cost_tail hc) x hx)
      (by linarith [r.unit]) (by linarith [r.unit]))
    rw [Pi.mul_apply, norm_mul]
    exact product_bound (hf.bound _ (r.path_mem hl b hx))
      (r.path_cost _ _ _ hd _ (p.cost_tail h1) x hx)
      (norm_nonneg _) (by linarith)
  · rw [show (print (p.head c) - g * print p.peak) - (g * print (p.tail 1) - print (p.tail c)) =
        (print (p.head c) + print (p.tail c)) -
        g * (print p.peak + print (p.tail 1)) by ring]
    refine PowerSeries.nat_le_order _ _ fun i hi => ?_
    rw [← norm_eq_zero, ← r.spin_norm b, norm_eq_zero]
    have h {k} (z : S.Mon n k → ℂ) := an z _ (disk_zero M)
    have ah : AnalyticAt ℂ g 0 := han _ (disk_zero M)
    rw [r.spin_sub b ((h _).add (h _)) (ah.mul ((h _).add (h _))),
      r.spin_mul b ah ((h _).add (h _)),
      r.spin_add b (h _) (h _), r.spin_add b (h _) (h _)]
    simp only [print, r.path_reads hb, map_sub]
    exact sub_eq_zero.mpr (p.writes_twist G fit l hl hb _ hi)

theorem display (fit : p.Fits G c f)
    (hc : C.Bobbin r.R V c) (hf : C.Bobbin r.R V f) :
    Display (p.report G c f) (V+14*r.B-r.loss) := by
  have B := r.unit
  have hd : Degree r.d r.m r.d := .inl rfl
  have ready : (p.report G c f).Ready D r.m r.R (V+13*r.B) (V+11*r.B-r.loss) := by
    refine ⟨?_, fun y hy hs' => ?_, fun l hl a => ?_⟩
    · have h := G.local_form hs p.peak r.R
      have e := G.local_form hs (p.head c) r.R
      exact ⟨fun hu x hx hy hs' => (e.anf hu x hx hy hs').sub
          ((hf.an hu x hx hy).mul (h.anf hu x hx hy hs')),
        fun hu x hx hy hs' => (e.ant hu x hx hy hs').sub
          ((hf.an hu x hx hy).mul (h.ant hu x hx hy hs'))⟩
    · have hp : ‖(G.form hs p.peak).f y‖ ≤ exp (12*r.B) :=
        (r.amp hd _ _ _ hs').trans
          (product_bound le_rfl (p.cost_head (.one le_rfl)) (norm_nonneg _) (by linarith))
      change ‖(G.form hs (p.head c)).f y - f y * (G.form hs p.peak).f y‖ ≤ _
      refine (norm_sub_le ..).trans (both (A:=V+12*r.B) (B:=V+12*r.B) ?_ ?_
        (by linarith) (by linarith))
      · exact (r.amp hd _ _ _ hs').trans
          (product_bound le_rfl (p.cost_head hc) (norm_nonneg _) (by linarith))
      · rw [norm_mul]
        exact product_bound (hf.bound _ hy) hp (norm_nonneg _) le_rfl
    · obtain ⟨b, rfl, hb⟩ := (G.move l).hit r.aligned a
      exact p.hears G fit hc hf l hl hb
  refine (r.probe hd _ ready).mono ?_
  rw [max_eq_left (by linarith)]
  linarith

end Run.Request

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
