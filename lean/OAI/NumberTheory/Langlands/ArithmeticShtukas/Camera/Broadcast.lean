module

public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.Price.Hrank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Staged.Engine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Listening
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Shutter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Impression
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Amplify

/-!
# Selling a paid invoice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}

variable [W.Sound]

namespace Tint

variable {D : TriCat.{0}} (T : Tint W D)

omit [W.Sound] in
@[simp]
lemma send_zero (X Y) : T.send (0 : W.arr X Y) = 0 :=
  (AddMonoidHom.mk' T.send (fun a b => T.send_add a b)).map_zero

/-- Sensor echoes. -/
lemma echoes {q : Price D} {d : ℝ} (rates : T.Rates q d) (dpos : 0 < d)
    {x y : K} {I : Type} [Fintype I] {z : I → K}
    {f : M → W.arr x y} (g : ∀ k, W.arr x (z k))
    {A B : D} {C : I → D} (i : T.obj x ≅ A) {a : M → (A ⟶ B)}
    (showing : T.Shows i f a)
    (b : ∀ k, A ⟶ C k)
    (reading : ∀ k, T.Reads i (g k) (b k))
    (w : ∀ k, W.arr y (z k))
    {basis : Set M} {ε : ℝ} (tiny : Small w ε)
    (sel : I → M → Bool)
    (agree : ∀ m ∈ basis, ∀ k, f m ≫ₐ w k = if sel k m then g k else 0)
    (p : ℝ) :
    Echo q (· ∈ basis) a (fun m k => if sel k m then b k else 0) p (d * ε) := by
  obtain ⟨j,e⟩ := showing
  choose j' e' using reading
  have h := T.rates_enter rates
  refine echo_of_kernel (fun _ => Stock.Sound.split _) T.enter (fun v => (h v).1.2)
    (T.exposed y ≪≫ j) (fun k => T.exposed (z k) ≪≫ j' k) w ?_ ?_
  · refine (q.r_le_mass ..).trans ((h _).2.trans (mul_le_mul_of_nonneg_left
      (tiny _ fun k => ?_) dpos.le))
    nth_rw 1 [show (w k).ker = ((bipro.lift w) ≫ₐ bipro.proj _ k).ker by
      rw [bipro.lift_proj]]
    rw [Mor.ker_seq, ← Mor.pull_bot]
    exact Mor.pull_mono _ bot_le
  · intro m hm k
    rw [Iso.trans_inv, Iso.trans_inv]
    erw [← cancel_epi i.hom, ← Category.assoc i.hom, ← e]
    have s := T.arrives (w k)
    have l : (T.exposed y).inv ≫ (T.enter.map (w k)).untri =
        T.send (w k) ≫ (T.exposed (z k)).inv := by
      erw [← cancel_epi (T.exposed y).hom, Iso.hom_inv_id_assoc,
        ← Category.assoc, ← s, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    erw [Category.assoc, Category.assoc j.inv, Iso.hom_inv_id_assoc, l,
      ← Category.assoc, ← T.send_seq, agree _ hm]
    split
    · erw [← Category.assoc i.hom, ← e', Category.assoc, Iso.hom_inv_id_assoc]
    · simp

end Tint

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


private lemma pixel_monitor {R : Receiver Y} (w : Listening G R) :
    Monitor (Y.P I) R.q (fun u : Pixel G => R.see u) := by
  obtain ⟨_,_,_,h⟩ := w.monitor 0
  refine w.monitor.shift (fun u => (h 0 1 (by norm_num) (by norm_num)).1 _) ?_
  exact fun L => ⟨L,fun u hu => ⟨⟨u,L.2.trans hu⟩,hu,⟨Iso.refl _⟩⟩⟩

variable {tap : M → (E.S ⟶ E.S)}
    {schedule : ℕ → Set M} {tags : ℕ → Tags E.S} {n : ℕ → ℕ}

/-- At a stage, the scheduled masks account for the taps and identity.
This condition can be tested at cell value V. -/
def Scheduled (tap : M → (E.S ⟶ E.S))
    (schedule : ℕ → Set M) (tags : ℕ → Tags E.S) (V : X.Act) : Prop :=
  ∀ t, let A := AddSubgroup.closure ((fun m => (tap m).app V) '' schedule t)
    𝟙 _ ∈ A ∧ ∀ j, ((tags t).tap j).app V ∈ A

lemma Scheduled.span {V : X.Act} (sch : Scheduled tap schedule tags V)
    (s : Finset (E.S ⟶ E.S)) (sub : (s : Set _) ⊆ Set.range tap) :
    ∃ b : Finset M, ∀ t m, m ∈ s ∨ Tests (tags t) m →
      m.app V ∈ AddSubgroup.closure
        ((fun a => (tap a).app V) '' ((b : Set M) ∪ schedule t)) := by
  classical
  choose m hm using fun x : s => sub x.prop
  refine ⟨Finset.univ.image m, fun t y hy => ?_⟩
  rcases hy with hy|hy
  · refine AddSubgroup.subset_closure ⟨m ⟨y,hy⟩,
      Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    exact congrArg (fun z => z.app V) (hm ⟨y,hy⟩)
  · refine AddSubgroup.closure_mono (Set.image_mono Set.subset_union_right) ?_
    exact tests_closure _ (sch t).1 (sch t).2 y hy

theorem readable_paid [LengthComplete W.C] {V : X.Act}
    {pos : Cooled G X V} {R : Receiver Y}
    (st : Staged R F) (hear : Listening G R)
    (sch : Scheduled tap schedule tags V)
    {Iva : Invoice G W x M A} (paid : Iva.Pays schedule n)
    (blade : Blade R tap F pos Iva) :
    Readable F (Set.range tap) tags n V := by
  have up : f ≤ -7/32 := by simpa only [neg_div] using st.hi
  obtain ⟨d,D,right,dpos,charge,film⟩ := blade
  obtain ⟨σ₀⟩ := st.nonempty
  refine ⟨pos, ?_, ?_, ?_⟩
  · obtain ⟨_,_,_,_,tints⟩ := film σ₀
    have ok : (Y.P I).Ioc f (f+1) ((h.act σ₀).obj (E.S.obj V)) := by
      refine hear.heart ?_ f st.lo up
      intro u
      obtain ⟨T,i,r,⟨j,_⟩,_⟩ := tints u
      exact ⟨fun _ h => R.q.high_iso ((r _).1.1 h) j,R.q.low_iso (r _).1.2 j⟩
    exact ⟨(st.colors σ₀).high_iff.mp ok.1, (st.colors σ₀).low_iff.mp ok.2⟩
  · obtain ⟨_,_,_,_,tints⟩ := film σ₀
    have ok : Dense (Y.P I) f (fun m => clause F pos σ₀ (tap m)) := by
      refine hear.dense _ ?_ f up
      intro u
      obtain ⟨T,i,r,a,_⟩ := tints u
      exact T.entry r dpos _ (paid.generates u) i a
    refine Dense.incoming ((dense_display (st.colors σ₀)).mp ?_)
    exact ok.iso (F.iso σ₀ ⟨_,pos⟩) (Iso.refl _) fun m => Category.comp_id _
  · intro S₀ sub multiplier η ηpos
    obtain ⟨b,span⟩ := sch.span S₀ sub
    obtain ⟨s,k,_,hi,_⟩ := (pixel_monitor hear).get (show -3/4 ≤ f by rw [neg_div]; exact st.lo) ⟨_,le_rfl⟩
    have kpos := hi.2.1
    obtain ⟨c,hc⟩ := paid.issue s b (η / k / d) multiplier (by positivity)
    refine ⟨max (k * (∑ _ ∈ s, d*c)) (d*c), ?_⟩
    filter_upwards [hc] with t ht
    obtain ⟨sht,ex⟩ := ht
    have view (j) (u) := charge u _ _ _ (ex.tag u j)
    let T : Rack F.B := ⟨sht.J,
      fun j => ⟨D (sht.req j), hear.heart (fun u => (view j u).1) _ st.lo up⟩,
      fun j => .heart (right (sht.req j))⟩
    refine ⟨T, ex.count, ?_, ?_⟩
    · apply le_max_of_le_left
      have bound j : (Y.P I).sine f (T.D j) ≤ k * ∑ u ∈ s, d * W.rank (sht.paper u j) := by
        rw [Price.sine_eq_r]
        refine (hi.cost (fun u _ => (view j u).1.2)).trans ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
          (R.q.r_le_mass ..).trans (view j u).2) kpos.le
      refine (Finset.sum_le_sum fun j _ => bound j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) kpos.le
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ex.right u hu) dpos.le
    · intro σ
      obtain ⟨p,C,left,rank,tints⟩ := film σ
      have budget : (∑ i, P.rank (C (sht.neg i))) ≤ d*c := by
        refine (Finset.sum_le_sum fun i _ => rank (sht.neg i)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ex.left dpos.le
      let ε := η/k/d
      have epspos : 0 < ε := by unfold ε; positivity
      refine hears_basis hi (mul_nonneg dpos.le epspos.le) ?_
        (le_max_of_le_right budget) (span t) (st.colors σ).exact.additive
        (fun m i j => if sht.sel i j m then left _ (sht.left i) else 0) ?_
      · rw [← le_div_iff₀' kpos, ← le_div_iff₀' dpos]
      intro u hu
      obtain ⟨Tin,i,r,a,cables⟩ := tints u
      obtain ⟨w,tiny,eq⟩ := ex.captures u hu p
      let col (k : sht.L × T.J) := (R.see u).map
        (P.op.map (left _ (sht.left k.1)) (T.via k.2)).unheart
      have same m (k : sht.L × T.J) :
          (R.see u).map (P.op.map
            (if sht.sel k.1 k.2 m then left _ (sht.left k.1) else 0)
            (T.via k.2)).unheart =
            if sht.sel k.1 k.2 m then col k else 0 := by
        have : (R.see u).Additive := hi.1 u
        split
        · rfl
        · have z {A C : P.Left} : P.op.map (0 : Mor A C) (T.via k.2) = 0 :=
            (AddMonoidHom.mk' (fun f : Mor A C => P.op.map f (T.via k.2))
              (fun _ _ => P.op.add_map ..)).map_zero
          rw [z]
          exact (R.see u).map_zero _ _
      simp only [same]
      exact Tin.echoes r dpos _ i a col
        (fun k => cables _ _ _ _ (ex.tag u k.2) _ (sht.left k.1)) w tiny
        (fun k => sht.sel k.1 k.2) (fun m hm k => eq m hm _ _) _
