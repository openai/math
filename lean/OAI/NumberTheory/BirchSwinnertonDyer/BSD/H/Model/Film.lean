module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.StageCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Codim
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# A single window of realized digit traces

A transition step between kernel geometry and evaluation predicates on tape.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open _root_.CategoryTheory CategoryTheory H2 P2 Count CountCat SharedCat Slot Filter

variable {σ : Scale} {p : Nat.Primes} {h : ℝ}

/-- A local length cabinet, with an assignment of a cut to each trace.
`Film.TrueTo` specifies its properties through a duration. -/
structure Film (p : Nat.Primes) (C : Cabinet.{0} (CountCat σ)) where
  draw {D : CountCat σ} : Trace p D → C.Cut D

variable {C : Cabinet.{0} (CountCat σ)}

namespace Film

structure TrueTo (F : Film p C) (h : ℝ) : Prop where
  nn : 0 ≤ h
  length (D : CountCat σ) : len (C.inc.obj D) = h * D.weight.toReal
  fee {D : CountCat σ} {f : Trace p D} (hf : f.Cap h) : codim (F.draw f) = f.cost
  mono {D : CountCat σ} {f g : Trace p D} (hf : f.Cap h) (hg : g.Cap h)
    (hfg : f.Forces g) : F.draw f ≤ F.draw g
  on_pair {D : CountCat σ} {f g : Trace p D} (hf : f.Cap h) (hg : g.Cap h) :
    F.draw (f.concat g) = F.draw f ⊓ F.draw g
  comp_le {D E : CountCat σ} {f : Trace p D} (hf : f.Cap h)
    (hE : ∀ n, Dies p (E n)) (e : ∀ n, E n →+ D n) :
    F.draw (f.comp hE e) ≤ C.pull (ofAdd E D e) (F.draw f)

end Film

variable {D E S : CountCat σ}

lemma pull_map (e : E ⟶ D) (d : S ⟶ E) (x : C.Cut D) :
    C.pull d (C.pull e x) = C.pull (d ≫ e) x := by
  simp [Cabinet.pull,Subobject.pull_comp]

lemma pull_inf (e : E ⟶ D) (x y : C.Cut D) :
    C.pull e (x ⊓ y) = C.pull e x ⊓ C.pull e y := Subobject.pull_inf ..

lemma pull_unit (x : C.Cut D) : C.pull (𝟙 _) x = x := by simp [Cabinet.pull]

lemma codim_pull_split (e : E ⟶ D) (d : D ⟶ E) (hd : d ≫ e = 𝟙 _) (x : C.Cut D) :
    codim (C.pull e x) = codim x := by
  refine le_antisymm (codim_pull_le ..) ?_
  have a : C.pull d (C.pull e x) = x := by rw [pull_map,hd,pull_unit]
  exact (congrArg codim a).ge.trans (codim_pull_le ..)

namespace Film.TrueTo

variable {F : Film p C} (R : F.TrueTo h)
include R

variable {f g : Trace p D}

lemma eq (hf : f.Cap h) (hg : g.Cap h) (hfg : f.Matches g) :
    F.draw f = F.draw g :=
  (R.mono hf hg hfg.forces).antisymm (R.mono hg hf hfg.symm.forces)

lemma comp_split (hf : f.Cap h) (hE : ∀ n, Dies p (E n))
    (e : ∀ n, E n →+ D n) (d : ∀ n, D n →+ E n)
    (hed : ∀ n x, e n (d n x) = x) :
    F.draw (f.comp hE e) = C.pull (ofAdd E D e) (F.draw f) := by
  have he : ofAdd D E d ≫ ofAdd E D e = 𝟙 _ := by
    rw [comp_ofAdd,← ofAdd_id]
    exact congrArg _ (funext fun n => AddMonoidHom.ext (hed n))
  apply eq_of_codim (R.comp_le hf _ _)
  rw [R.fee (show (f.comp hE e).Cap h from hf),codim_pull_split _ _ he,R.fee hf,
      f.cost_comp_of_surj _ (fun n x => ⟨_,hed n x⟩)]

/-- Comap of traces realizes preimage, via an auxiliary graph
factoring the constraint through split epimorphisms. -/
lemma comp (hf : f.Cap h) (hE : ∀ n, Dies p (E n)) (e : ∀ n, E n →+ D n) :
    F.draw (f.comp hE e) = C.pull (ofAdd E D e) (F.draw f) := by
  let S := E.prod D
  let i : ∀ n, E n →+ S n := fun _ => .inl _ _
  let j : ∀ n, D n →+ S n := fun _ => .inr _ _
  let d : ∀ n, S n →+ E n := fun _ => .fst _ _
  let u : ∀ n, S n →+ D n := fun _ => .snd _ _
  let w : ∀ n, S n →+ D n := fun n => (e n).comp (d n) + u n
  have hw (n x) : w n (j n x) = x := by change e n 0 + x = x; simp
  have hwd : ofAdd E S i ≫ ofAdd S D w = ofAdd E D e := by
    rw [comp_ofAdd]
    refine congrArg _ (funext fun n => AddMonoidHom.ext fun x => ?_)
    exact add_zero (e n x)
  have hd : ofAdd E S i ≫ ofAdd S E d = 𝟙 _ := by rw [comp_ofAdd,← ofAdd_id]; rfl
  have hu : ofAdd E S i ≫ ofAdd S D u = 0 := by rw [comp_ofAdd,← ofAdd_zero]; rfl
  have hS : ∀ n, Dies p (S n) := fun n => (hE n).prod (f.dies n)
  let fe := f.comp hE e
  have he : fe.Cap h := hf
  have hue : (f.comp hS u).Cap h := hf
  have hwe : (f.comp hS w).Cap h := hf
  have hde : (fe.comp hS d).Cap h := hf
  have hm := f.graph f (Trace.Matches.refl f).forces hE hS e d u
  have heq := R.eq ((Trace.cap_concat ..).2 ⟨hde,hue⟩) ((Trace.cap_concat ..).2 ⟨hwe,hue⟩) hm
  rw [R.on_pair hde hue,R.on_pair hwe hue,R.comp_split he _ d i (fun _ _ => rfl),
      R.comp_split hf _ u j (fun _ _ => rfl),R.comp_split hf _ w j hw] at heq
  have hp := congrArg (C.pull (ofAdd E S i)) heq
  simp only [pull_inf,pull_map,hwd,hd,hu,pull_unit] at hp
  simpa [Cabinet.pull] using hp

lemma empty (hD : ∀ n, Dies p (D n)) : F.draw (.empty hD) = ⊤ := by
  have he : (Trace.empty hD).Matches (.full hD 0) :=
    Eventually.of_forall fun _ _ hr => by
      simp [Trace.ker_empty,Trace.ker_full _ _ _ hr,Ink.slide_zero]
  rw [← codim_eq_zero, R.fee (Trace.cap_empty ..),he.cost_eq,Trace.cost_full _ le_rfl]
  simp

end Film.TrueTo

variable {K : Type} [Field K] [NumberField K] {c : Coords σ} {M : Radix σ}
  {U V : Job p K c}

namespace Film

variable (F : Film p C)

/-- Evaluation kernel on a general tape through job tests.
Take the join over available presentations, so the formula does
not take a selected precision as an argument. -/
def eval (h : ℝ) (M : Radix σ) (U : Job p K c) : C.Cut (spool K c M) :=
  sSup {x | ∃ z, ∃ f : Trace p (digits K c p z), f.Cap h ∧ U.Presents f ∧
    x = C.pull (digit K c M p z) (F.draw f)}

namespace TrueTo
variable {F} (R : F.TrueTo h) {x : ℝ} {f : Trace p (digits K c p x)}
include R

lemma eval_of (M : Radix σ) (hf : f.Cap h) (hU : U.Presents f) :
    F.eval h M U = C.pull (digit K c M p x) (F.draw f) := by
  refine le_antisymm (sSup_le ?_) (le_sSup (show ∃ _, _ from ⟨_,_,hf,hU,rfl⟩))
  rintro _ ⟨y,g,hg,hV,rfl⟩
  rw [digit_down _ _ _ _ (le_max_right x y), ← pull_map,
      digit_down _ _ _ _ (le_max_left x y), ← pull_map]
  have hd := digits_dies K c p (max x y)
  rw [← R.comp hg hd,← R.comp hf hd]
  apply Subobject.pull_mono
  apply R.mono (by exact hg) (by exact hf)
  exact (hV.raise _).ker_sub (hU.raise _) (.of_le le_rfl)

/-- Upper bound by workspace colength. -/
lemma eval_le_cost (M : Radix σ) (hU : U.Finishes h) :
    codim (F.eval h M U) ≤ U.cost := by
  obtain ⟨_,_,hf,hU⟩ := hU
  rw [R.eval_of M hf hU,hU.cost_eq,← R.fee hf]
  exact codim_pull_le ..

lemma eval_mono (M : Radix σ) (hU : U.Finishes h) (hV : V.Finishes h)
    (sub : U.Sub V) : F.eval h M U ≤ F.eval h M V := by
  obtain ⟨_,⟨_,hf,hu⟩,_,hg,hv⟩ := (hU.eventually.and hV.eventually).exists
  rw [R.eval_of M hf hu,R.eval_of M hg hv]
  exact Subobject.pull_mono _ (R.mono hf hg (hu.ker_sub hv sub))

lemma eval_top (M : Radix σ) : F.eval h M (⊤ : Job p K c) = ⊤ := by
  rw [R.eval_of M (Trace.cap_empty ..) (Job.Presents.top (x := 0)), R.empty]
  exact Subobject.pull_top _

lemma eval_inf (M : Radix σ) (hU : U.Finishes h) (hV : V.Finishes h) :
    F.eval h M (U ⊓ V) = F.eval h M U ⊓ F.eval h M V := by
  obtain ⟨_,⟨_,hf,hu⟩,_,hg,hv⟩ := (hU.eventually.and hV.eventually).exists
  rw [R.eval_of M ((Trace.cap_concat ..).mpr ⟨hf,hg⟩) (hu.inf hv),
      R.eval_of M hf hu,R.eval_of M hg hv,R.on_pair hf hg,pull_inf]

lemma eval_iInf (M : Radix σ) {ι : Type*} [Finite ι] {W : ι → Job p K c} (hu : ∀ i, (W i).Finishes h) :
    F.eval h M (⨅ i, W i) = ⨅ i, F.eval h M (W i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, (s.inf W).Finishes h ∧ F.eval h M (s.inf W) = s.inf fun i => F.eval h M (W i) by
    simpa only [Finset.inf_univ_eq_iInf] using (this Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact ⟨.top,R.eval_top _⟩
  | @insert i s _ ih =>
    simp only [Finset.inf_insert,R.eval_inf M (hu i) ih.1,ih.2]
    exact ⟨(hu i).inf ih.1,trivial⟩

/-- Job preimages = evaluation preimages whenever digitization commutes. -/
lemma eval_pull {L : Type} [Field L] [NumberField L] {d : Coords σ} {N : Radix σ}
    {W : Job p L d} (hW : W.Finishes h)
    {u : spool K c M ⟶ spool L d N} {e : Lines K c L d} (hu : Digitizes p e u) :
    C.pull u (F.eval h N W) = F.eval h M (Job.pull e W) := by
  obtain ⟨x,f,hf,hW⟩ := hW
  rw [R.eval_of N hf hW,R.eval_of M (by exact hf) (hW.pull e le_rfl),
    R.comp hf,pull_map,pull_map,hu]
  rfl

lemma eval_digit (hu : U.Presents f) (hf : f.Cap h) :
    F.eval h (pRadix σ p x) U = F.draw f := by
  rw [R.eval_of _ hf hu,digit_self,pull_unit]

lemma eval_digit_cost (hu : U.Valid h x) :
    codim (F.eval h (pRadix σ p x) U) = U.cost := by
  obtain ⟨_,hf,hu⟩ := hu
  rw [R.eval_digit hu hf,R.fee hf,hu.cost_eq]

lemma digits_len {x : ℝ} (hx : 0 ≤ x) :
    len (C.inc.obj (digits K c p x)) =
      h * (c.volume * Module.finrank ℚ K * (x * Real.log p.val)) := by
  rw [R.length, digits, spool_weight, ENNReal.toReal_ofReal]
  · simp [pRadix,posPart_of_nonneg hx]
  · exact mul_nonneg (mul_nonneg c.volume_nonneg (by positivity)) (Radix.nonneg _)

/-- If width pays for precision y < x, while the job needs x,
only the missing strip contributes to lost codimension. -/
lemma eval_loss (M : Radix σ) (hu : U.Valid h x) {y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (hw : y * Real.log p.val < M.width) :
    U.cost - codim (F.eval h M U) ≤
      h * (c.volume * Module.finrank ℚ K * Real.log p.val * (x-y)) := by
  obtain ⟨g,hg⟩ := digit_split K c M p y (by rwa [posPart_of_nonneg hy])
  have e : len (C.inc.obj (digits K c p y)) ≤ codim (C.pull (digit K c M p x) ⊥) := by
    rw [← codim_bot,← codim_pull_split _ _ hg,digit_down _ _ _ _ hxy,← pull_map]
    exact codim_anti (Subobject.pull_mono _ bot_le)
  obtain ⟨f,hf,hu⟩ := hu
  have d := pull_delta (C.inc.map (digit K c M p x)) (bot_le (a := F.draw f))
  rw [codim_bot] at d
  rw [R.eval_of _ hf hu,hu.cost_eq,← R.fee hf]
  rw [R.digits_len hy] at e
  rw [R.digits_len (hy.trans hxy)] at d
  linarith only [e,d]

end Film.TrueTo

/-- Films with cut compatibility for steep towers, expressed here just via colength. -/
structure Cinema (p : Nat.Primes) (C : ℝ → Cabinet.{0} (CountCat σ)) where
  atTime (h : ℝ) : Film p (C h)
  good {h : ℝ} : 0 ≤ h → (atTime h).TrueTo h
  superadd {K : Type} [Field K] [NumberField K] {c : Coords σ}
    {U : ℝ → Job p K c} {τ L : ℝ} (M : Radix σ) (hU : Job.Steep U τ L)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      codim ((atTime s).eval s M (U s)) + codim ((atTime t).eval t M (U t)) ≤
        codim ((atTime (s+t)).eval (s+t) M (U (s+t)))

namespace Cinema

variable {C : ℝ → Cabinet.{0} (CountCat σ)} (F : Cinema p C)

abbrev eval (h : ℝ) (M : Radix σ) (U : Job p K c) :=
  (F.atTime h).eval h M U

variable {τ L : ℝ}

/-- Width activation at the endpoint included, via superadditivity at all scales. -/
lemma exact_codim {W : ℝ → Job p K c} (hw : Job.Steep W τ L)
    (hτ : 0 < τ) (hm : τ * Real.log p.val ≤ M.width) (ρ : ℝ)
    (hh : 0 ≤ h) (hc : ∀ t, 0 ≤ t → t ≤ h → (W t).cost = t * ρ) :
    codim (F.eval h M (W h)) = h * ρ := by
  apply le_antisymm (((F.good hh).eval_le_cost M (hw.finishes hh)).trans_eq (hc _ hh le_rfl))
  rw [← sub_nonpos]
  refine precision_loss hτ hh L (c.volume * Module.finrank ℚ K * Real.log p.val)
    (fun t => t*ρ - codim (F.eval t M (W t))) ?_ ?_
  · intro t ht _
    linarith only [F.superadd M hw ht ht]
  · intro t ht ht' x y hx hx' hy hy'
    rw [← hc _ ht ht']
    exact (F.good ht).eval_loss M (hw.valid ht hx) hy (hy'.le.trans hx')
      ((mul_lt_mul_of_pos_right hy' (log_pos p)).trans_le hm)

/-- Basic width activation. -/
lemma codim_basic (e : K →+* CPlus p) (c : Coords σ) (B : FreqBox)
    (hm : B.Active p M.width) (hh : 0 ≤ h) :
    codim (F.eval h M ((Wash.basic e).job B c h)) = h * (c.volume * B.μ) :=
  F.exact_codim (Wash.steep ..) B.pos hm _ hh (fun _ ht _ => Wash.cost_basic _ _ _ ht)

lemma codim_joint {ι : Type} [Fintype ι]
    (W : ι → Wash p K) (c : Coords σ) (B : ι → FreqBox)
    (hm : ∀ i, (B i).Active p M.width) (ρ : ι → ℝ)
    (hh : 0 ≤ h) (hc : ∀ i t, 0 ≤ t → ((W i).job (B i) c t).cost = t * ρ i)
    (he : ∀ n, ∀ r ∈ belt p, Pairwise (fun i j =>
      cellIdeal p σ (W i).gen h (B i) n r ⊔ cellIdeal p σ (W j).gen h (B j) n r = ⊤)) :
    codim (⨅ i, F.eval h M ((W i).job (B i) c h)) = h * ∑ i, ρ i := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => (B i).h) Finset.univ_nonempty
    obtain ⟨L,hL⟩ := (Set.finite_range fun i => (B i).b / Real.log p.val).bddAbove
    unfold eval
    rw [← (F.good hh).eval_iInf M (fun i => (Wash.steep ..).finishes hh)]
    apply F.exact_codim
      (Job.Steep.iInf (fun i => (Wash.steep (W i) (B i) c).mono (hj i (Finset.mem_univ i))
        (hL (Set.mem_range_self i)))) (B j).pos (hm j) _ hh
    intro t ht ht'
    rw [Wash.cost_multi _ _ _ ht ht' he,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hc i _ ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Cinema
