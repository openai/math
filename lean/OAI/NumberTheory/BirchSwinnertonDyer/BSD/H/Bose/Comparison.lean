module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Ops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open MvPolynomial hiding vars rename
open scoped Classical

variable {P Q K R S Λ Γ I J : Type} [Field K]


open Flat

/-- Model with unit labels -/
abbrev Model (P S K : Type) [Field K] := Bose P S K Unit

def fee (p : TF P K) (t : ℝ) (σ : S → Pair P) : Model P S K → EReal :=
  val p t σ 1

lemma fee_eq (p : TF P K) (t : ℝ) (σ : S → Pair P) (m) :
    fee p t σ m = (fac t σ m).price p := by rw [fee,val,one_mul]

section Feed
variable (z : S → Signal R K Λ)

/-- Evaluate a model form on wires `z`. -/
def feed : Signal S K Unit →+* Signal R K Λ :=
  RingHom.pi fun l => (aeval (fun i => z i l)).toRingHom.comp (Pi.evalRingHom _ ())

lemma feed_X (i) : feed z (Signal.X i) = z i := by
  ext l : 1
  exact aeval_X ..

/-- Evaluate all taps on wires `z`. -/
def run (m : Model P S K) : Bose P R K Λ :=
  m.map fun a => (feed z a.1,a.2)

lemma run_append (m n : Model P S K) :
    run z (m ++ n) = run z m ++ run z n := List.map_append
lemma feed_rename (f : R → I) (a) :
    Signal.rename f (feed z a) = feed (fun i => Signal.rename f (z i)) a := by
  ext l : 1
  exact DFunLike.congr_fun (comp_aeval (fun i => z i l) (MvPolynomial.rename f)) (a ())

lemma run_rename (f : R → I) (m : Model P S K) :
    rename f (run z m) = run (fun i => Signal.rename f (z i)) m := by
  simp [rename,run,Function.comp_def,feed_rename]

lemma run_X_map (m : Model P S K) (f : S → R) :
    run (fun i => Signal.X (f i)) m = rename f (pull (fun _ : Λ => ()) m) := by
  have e (a : Signal S K Unit) : feed (fun i => Signal.X (f i)) a =
      Signal.rename f (Signal.pull (fun _ : Λ => ()) a) := by
    ext l : 1
    exact DFunLike.congr_fun (MvPolynomial.rename_eq_aeval f).symm (a ())
  simp [run,rename,pull,e,Function.comp_def]

lemma run_X (m : Model P S K) :
    run (Λ := Unit) Signal.X m = m := by
  refine (run_X_map _ id).trans ?_
  have e (a : Signal S K Unit) : Signal.rename id (Signal.pull (fun _ : Unit => ()) a) = a := by
    ext l : 1; simp
  simp [rename,pull,Function.comp_def,e]
lemma pf_run (t : ℝ) (m : Model P S K) :
    ∃ (I : Type) (L : Layout P I) (a : I → MvPolynomial S K),
      pf t m = Factor.of L (fun _ => a) ∧
      pf t (run z m) = Factor.of L (fun l i => aeval (fun j => z j l) (a i)) := by
  induction m with
  | nil =>
    simp only [run,List.map_nil,pf_nil,Factor.one_def]
    exact ⟨_,_,_,rfl,Factor.of_congr rfl (by simp)⟩
  | cons a m ih =>
    obtain ⟨I,L,b,h,g⟩ := ih
    rw [show run z (a::m) = (feed z a.1,a.2)::run z m from rfl,
        pf_cons,pf_cons,h,g,tap,tap,Factor.of_mul,Factor.of_mul]
    refine ⟨_,_,(fun i : ℕ × I => a.1 () ^ i.1 * b i.2),rfl,Factor.of_congr rfl ?_⟩
    intro l i
    rw [map_mul,map_pow]; rfl

end Feed

def wires [Fintype S] (σ : S → Pair P) (z : S → Signal R K Λ) : Bose P R K Λ :=
  Finset.univ.toList.map fun i => (z i,σ i)

/-- Integer linear forms on indicated variables -/
def forms (D : Set S) : AddSubgroup (Signal S K Unit) :=
  AddSubgroup.closure (Signal.X '' D)

lemma forms_X {D : Set S} {i} (h : i ∈ D) : (Signal.X i : Signal S K Unit) ∈ forms D :=
  AddSubgroup.subset_closure ⟨i,h,rfl⟩

lemma forms_le {D : Set S} {G : AddSubgroup (Signal S K Unit)}
    (h : ∀ i ∈ D, Signal.X i ∈ G) : forms D ≤ G :=
  (AddSubgroup.closure_le _).mpr (Set.image_subset_iff.mpr h)

lemma forms_mono {D D' : Set S} (h : D ⊆ D') :
    forms (K := K) D ≤ forms D' := forms_le fun _ hi => forms_X (h hi)

def Linear (m : Model P S K) : Prop :=
  ∀ a ∈ m, a.1 ∈ forms Set.univ

lemma feed_add (z w : S → Signal R K Λ) {a} (h : a ∈ forms Set.univ) :
    feed (z+w) a = feed z a + feed w a := by
  induction h using AddSubgroup.closure_induction with
  | mem a h => obtain ⟨_,_,rfl⟩ := h; simp [feed_X]
  | zero => simp
  | add _ _ _ _ i j => rw [map_add,map_add,map_add,i,j,add_add_add_comm]
  | neg _ _ i => simp [i,add_comm]

lemma High.feed {z w : S → Signal R K Λ} {a} (h : a ∈ forms Set.univ)
    {d x} (g : ∀ i, High d x (z i) (w i)) :
    High d x (Bose.feed z a) (Bose.feed w a) := by
  induction h using AddSubgroup.closure_induction with
  | mem a h =>
    obtain ⟨i,_,rfl⟩ := h
    rw [feed_X,feed_X]; exact g i
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ _ _ i j => rw [map_add,map_add]; exact i.add j
  | neg _ _ i => rw [map_neg,map_neg]; exact i.neg

lemma Face.append {d} {a b c e : Bose P R K Λ}
    (h : Face d a b) (g : Face d c e) :
    Face d (a++c) (b++e) := by
  induction h with
  | nil => exact g
  | cons f _ ih => exact .cons f ih

variable [Finite Λ] [Fintype S]
variable (p : TF P K) (t : ℝ) (ρ : R → Pair P) (A : Factor P K Λ)
variable (σ : S → Pair P) (z : S → Signal R K Λ) {s : Bose P R K Λ}

lemma pipe (m : Model P S K) (h : ∀ i, Has p t ρ A s (z i) (σ i)) :
    val p t ρ A (run z m ++ s) ≤ val p t ρ A s + fee p t σ m := by
  have e : val p t ρ A (wires σ z ++ s) = val p t ρ A s :=
    Has.append (by
      intro a ha
      obtain ⟨i,-,rfl⟩ := List.mem_map.mp ha
      exact h i)
  obtain ⟨I,L,a,f,g⟩ := pf_run z t m
  rw [←e,fee_eq,val,val,←Factor.price_mul_const,mul_assoc,
      fac_pf,fac_pf,fac_pf,pf_append,pf_append,f,g,wires,pf_all]
  cases pf t s with | of J M b =>
  simp only [Factor.of_mul,pack_of,Factor.pull_of]
  refine le_of_plus0 (kernel p A (fun i j =>
    if (i.1,i.2.1) = ((((i.2.2 : S → ℕ),j.1.2),j.2),j.1.1) then 1 else 0) ?_ ?_ ?_)
  · exact Format.Sep.delta
      (G := ((((taps t σ).prod M).prod (rows t ρ)).prod L).fmt)
      _ _ (fun _ _ _ e => ⟨e.1.1,e.1.2.1⟩)
      (fun _ _ _ e => ⟨⟨⟨e.1.2.2,e.2.1.2⟩,e.2.2⟩,e.2.1.1⟩)
  · rintro ⟨i,k,d⟩ j
    split
    · rename_i h
      dsimp only at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have e : (rows t σ).score d = -(taps t σ).score d := by
        rw [rows_score,Finsupp.sum_fintype _ _ (by simp),taps_score]
        simp [neg_div]
      rw [LogVal.map_one,←WithBot.coe_zero,WithBot.coe_le_coe]
      simp only [Layout.prod_score,e]
      exact le_of_eq (by ring)
    · simp
  · rintro l ⟨⟨k,j⟩,n⟩
    let F (d : S →₀ ℕ) := ((((d : S → ℕ),j),n),k,d)
    refine ⟨(a k).support.image F, ?_,?_⟩
    · rintro ⟨i,k',d⟩ hi g
      split at g
      · rename_i h
        dsimp only at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact Finset.mem_image_of_mem F (mem_support_iff.mpr (mul_ne_zero_iff.mp hi).2)
      · contradiction
    · rw [Finset.sum_image (by intro d _ d' _ e; exact congrArg (fun i => i.2.2) e)]
      simp [F,aeval_def,eval₂_eq',Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc,coeff_C_mul,mul_comm]

section
omit [Fintype S]

lemma left_val (s : Bose P R K Λ) :
    val p t (Sum.elim ρ σ) A (rename Sum.inl s) = val p t ρ A s := by
  rw [val,val,fac_rename_impl t ρ (Sum.inl_injective.injOn) (fun _ _ => rfl)]

lemma split_val (s : Bose P R K Λ) (m : Model P S K) :
    val p t (Sum.elim ρ σ) A
        (rename Sum.inl s ++ run (fun i => Signal.X (.inr i)) m) =
      val p t ρ A s + fee p t σ m := by
  rw [run_X_map,val,fac_append_impl,fac_rename_impl t ρ Sum.inl_injective.injOn
      (fun _ _ => rfl),fac_rename_impl t σ Sum.inr_injective.injOn (fun _ _ => rfl),
      fac_pull_impl,←mul_assoc,Factor.price_mul_const,val,fee_eq]
  exact Set.disjoint_left.mpr fun _ h g => by
    obtain ⟨_,_,rfl⟩ := vars_rename _ _ h
    obtain ⟨_,_,e⟩ := vars_rename _ _ g
    contradiction

end

/-- Universal upper bound on increment. In model `m` we tap linear forms
and then add further linear taps `n`. Then in any system where we have
the row and `m` taps on some wires `z`, the analogous addition costs
at most the model increment (using finiteness to cancel the model
when desired).

The proof uses both contraction and degeneration. Create fresh rows X at
the model pairs. Both z and X are available at model row pairs, so use pipe
to add taps of n,m evaluated at z+X. Restore m on X alone by linearity,
erasing the translated m. Degenerate the translated n-taps to n-on-z:
the least X-degree (counting X negatively in the High degeneration)
keeps m-on-X unchanged (homogeneous). Erase extra taps, split.
-/
theorem compare_model {m n : Model P S K}
    (hm : Linear m) (hn : Linear n)
    (hx : ∀ i, Has p t ρ A s (z i) (σ i))
    (hy : ∀ a ∈ m, Has p t ρ A s (feed z a.1) a.2) :
    val p t ρ A (run z n ++ s) + fee p t σ m ≤
      val p t ρ A s + fee p t σ (n ++ m) := by
  let f := Sum.elim ρ σ
  let V := val p t f A
  let X : S → Signal (R ⊕ S) K Λ := fun i => Signal.X (.inr i)
  let y : S → Signal (R ⊕ S) K Λ := fun i => Signal.rename Sum.inl (z i)
  let d := Sum.elim (fun _ : R => (0:ℤ)) (fun _ : S => -1)
  let s₀ := rename (S := R ⊕ S) Sum.inl s
  let u := wires σ z ++ run z m
  let s₁ := rename (S := R ⊕ S) Sum.inl (u ++ s)
  calc
    _ = V (run y n ++ s₀ ++ run X m) := by
      rw [← split_val]
      have e : rename Sum.inl (run z n ++ s) = run y n ++ s₀ :=
        (List.map_append).trans (congrArg (· ++ s₀) (run_rename ..))
      rw [e]
    _ ≤ V (run (y+X) n ++ s₀ ++ run X m) := by
      have hX i : High d (-1) (X i) (X i) := High.X (d := d) (.inr i)
      have hi i : High d 0 ((y+X) i) (y i) := by
        have h : High d 0 (y i) (y i) := High.vars_zero (by
          intro r hr
          obtain ⟨_,_,rfl⟩ := Signal.vars_rename _ _ hr
          rfl)
        simpa using h.add ((hX i).drop (by decide))
      refine val_face p t f A (d := d)
        ((Face.append (Face.of_map ?_) (Face.zero ?_)).append (Face.of_map ?_))
      · exact fun a ha => ⟨rfl,0,High.feed (hn a ha) hi⟩
      · intro r hr; obtain ⟨_,_,rfl⟩ := vars_rename _ _ hr; rfl
      · exact fun a ha => ⟨rfl,-1,High.feed (hm a ha) hX⟩
    _ ≤ V (run (y+X) (n ++ m) ++ s₁) := by
      rw [run_append]
      refine Has.bound ?_
      intro a ha
      rcases List.mem_append.mp ha with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Has.mem (by simp [h])
        · refine Has.mem (List.mem_append_right _ ?_)
          exact List.map_subset _ (List.subset_append_right _ _) h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      dsimp only
      rw [show feed X b.1 = feed (y+X) b.1 - feed y b.1 by
        rw [feed_add _ _ (hm _ hb),add_sub_cancel_left]]
      refine Has.sub (.mem ?_) (.mem (List.mem_append_right _ ?_))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb))
      · exact List.mem_map.mpr
          ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hb)),
            Prod.ext (feed_rename ..) rfl⟩
    _ ≤ V s₁ + fee p t σ (n ++ m) := by
      apply pipe
      intro i
      change Has _ _ _ _ _ (y i + X i) (f (.inr i))
      refine Has.add (.mem ?_) (Has.row (ρ := f) (.inr i))
      exact List.mem_map.mpr ⟨(z i,σ i),
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (a := i) (by simp))),rfl⟩
    _ = _ := by
      congr 1
      refine (left_val p t ρ A σ (u ++ s)).trans (Has.append ?_)
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact hx _
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h; exact hy b hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
