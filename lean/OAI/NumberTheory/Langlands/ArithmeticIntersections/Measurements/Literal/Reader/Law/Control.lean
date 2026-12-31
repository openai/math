module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Dress

/-!
# Splitting and controlling small tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

open Classical

namespace Reader.Law

variable {s : Scale}
variable {F : Type} [CommRing F] {p : Budget s F}
variable {N L : Type} {T U : Tag N}
variable {D : ProbeData.{1}} {r : Reader s F N D}
variable (h : r.Law p)
include h

lemma split
    {L} [Finite L] (bg : D.Fam L) (w : Finset (Book N)) (T : Tag N) :
    ∃ C : ℝ, ∀ {A B U} {f : Entries F L A B (T ⊗ₜₛ U)},
      Valid p A B (T ⊗ₜₛ U) f → A.On w → B.On w → U.fmt.On w →
      ∀ c : ℝ, (∀ l t, r.price A B U (fun u => f l (t,u)) ≤ c) →
      (r.read A B (T ⊗ₜₛ U) f).eval bg ≤ ↑(C + c) := by
  let J := L × T.Val
  let signal (j : J) : Entries F L (.one (s := s)) .one T :=
    fun l t _ _ _ => if j = (l,t) then 1 else 0
  have vs (j) : Valid p .one .one T (signal j) :=
    .forward rfl (fun i => Empty.elim i) fun l t => .of_bool rfl (by
      unfold signal; intros; split <;> simp)
  obtain ⟨S,hS⟩ : ∃ S : ℝ, ∀ j, (r.read .one .one T (signal j)).eval bg ≤ ↑S := by
    let u (j) := (r.read .one .one T (signal j)).eval bg
    obtain ⟨S,hS⟩ := (Set.finite_range (fun j => (u j).toReal)).bddAbove
    exact ⟨S,fun j => (EReal.le_coe_toReal (h.finite (vs j) bg).ne).trans
      (EReal.coe_le_coe (hS (Set.mem_range_self j)))⟩
  obtain ⟨C,hs⟩ := h.sum (w ∪ T.fmt.support) bg
  refine ⟨S + C * Real.log (Nat.card J), ?_⟩
  intro A B U f vf aw bw uw c hc
  let x (j : J) (u) := f j.1 (j.2,u)
  have vx {M : Type} (j) : Valid p A B U (fun _ : M => x j) := ⟨vf.grade, fun _ _ => vf.runs ..⟩
  let g (j : J) : Entries F L A B (T ⊗ₜₛ U) :=
    fun l t k b a => signal j l t.1 k () () * x j t.2 k b a
  have v (j) : Valid p A B _ (g j) ∧
      (r.read A B (T ⊗ₜₛ U) (g j)).eval bg ≤ ↑(S + c) := by
    obtain ⟨vg,eq⟩ := h.rewire ((vs j).tensor (vx j)) (.symm (.left _)) (.symm (.left _))
      (g := g j) fun _ _ => .of_forall fun _ _ _ => rfl
    refine ⟨vg,?_⟩
    rw [eq,h.tensor (vs j) (vx j),h.constant (x j) (vx j),← Probe.shift_eq,
      Probe.eval_shift,EReal.coe_add]
    exact add_le_add (hS j) (hc _ _)
  have e : f = fun l t k b a => ∑ᶠ j, g j l t k b a := by
    funext l t k b a
    rw [finsum_eq_single _ (l,t.1)]
    · simp [g,signal,x]
    · intro j hj; simp [g,signal,hj]
  rw [e, add_right_comm S _ c, EReal.coe_add]
  refine (hs g vf.grade (fun i => Finset.mem_union_left _ (aw i))
    (fun i => Finset.mem_union_left _ (bw i)) ?_ (fun j => (v j).1)).trans
      (add_le_add (iSup_le fun j => (v j).2) le_rfl)
  intro x hx a b
  rw [Finset.mem_union,not_or] at hx
  exact ⟨T.fmt.on_support hx.2 ..,uw hx.1 ..⟩

omit h in
lemma finsum_inj {M α β : Type} [AddCommMonoid M] [Finite α] [Finite β]
    (e : α → β) (he : Function.Injective e) {f : α → M} {g : β → M}
    (h' : ∀ i ∉ Set.range e, g i = 0) (h : ∀ i, f i = g (e i)) :
    ∑ᶠ i, f i = ∑ᶠ i, g i := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_of_injective e he f g h' h

omit h in
lemma finsum_mul_left {ι : Type} [Finite ι] (c : F) (f : ι → F) :
    c * ∑ᶠ i, f i = ∑ᶠ i, c * f i := by
  let := Fintype.ofFinite ι
  simp [finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma control
    {A B T} {L I J K : Type} [Finite L] [Finite I] [Finite J] [Finite K]
    (x : Book N) (key : L → K) (a : I → ℝ) (b : J → ℝ)
    (f : Entries F L A B (.single x a ⊗ₜₛ T)) (hf : Valid p A B (.single x a ⊗ₜₛ T) f)
    (m : K → s.ι → J → I → F)
    (hm : ∀ v j i, p.adm (fun k => {m v k j i}))
    (c : ℝ)
    (cost : ∀ d > c, ∀ v j i, ∀ᶠ k in s.U, p.le k (m v k j i) (d + a i - b j))
    (g : Entries F L A B (.single x b ⊗ₜₛ T))
    (eq : ∀ l j t, ∀ᶠ k in s.U, ∀ y z, g l (j,t) k y z =
      ∑ᶠ i, m (key l) k j i * f l (i,t) k y z) :
    r.record x key * r.read A B (.single x b ⊗ₜₛ T) g ≤
      (r.record x key * r.read A B (.single x a ⊗ₜₛ T) f).shift c := by
  let w (u : K × J × I) := b u.2.1 - a u.2.2
  let W := Tags.single x w
  let M (u : W.Val) : Block F (.one (s := s)) .one :=
    fun k _ _ => m u.1 k u.2.1 u.2.2
  have av (u) : Allowed p _ _ (M u) := by
    refine ⟨rfl,p.adm_mono (hm u.1 u.2.1 u.2.2) (.of_forall fun k => ?_)⟩
    rintro _ ⟨_,_,rfl⟩
    exact rfl
  have vm {L : Type} : Valid p .one .one W (fun _ : L => M) :=
    .forward rfl (fun i => Empty.elim i) fun _ => av
  have cm : r.price .one .one W M ≤ ↑c := by
    refine h.instant x w M (fun i => Empty.elim i) (fun i => Empty.elim i) rfl av c ?_
    rintro d hd ⟨v,j,i⟩
    filter_upwards [cost d hd v j i] with k e _ _
    apply p.le_mono e
    simp [w]; linarith

  let R := Tags.single x (0 : K → ℝ)
  let S := R ⊗ₜₛ Tags.single x a ⊗ₜₛ T
  let G := R ⊗ₜₛ Tags.single x b ⊗ₜₛ T
  let ticket : Entries F L (.one (s := s)) .one R :=
    fun l t _ _ _ => if key l = t then 1 else 0
  have vt : Valid p .one .one R ticket :=
    .forward rfl (fun i => Empty.elim i) fun l t => .of_bool rfl (by
      unfold ticket; intros; split <;> simp)

  let e (u : (W ⊗ₜₛ S).Val) : Option G.Val :=
    if u.1.1 = u.2.1 ∧ u.1.2.2 = u.2.2.1 then some (u.2.1,u.1.2.1,u.2.2.2) else none
  have erase : Directed.Erasure (W ⊗ₜₛ S).fmt G.fmt (fun _ => True) e := by
    constructor
    · intro u _ hn; use x
      intro v _ h
      simpa [e,h.1 (by simp),h.2.1 (by simp),h.2.2.1 (by simp)] using hn
    · intro u v _ _ a b ha hb y h
      simp [e] at ha hb
      obtain ⟨_,rfl⟩ := ha; obtain ⟨_,rfl⟩ := hb
      exact ⟨h.2.1,fun e => congrArg (fun u => u.2.1) (h.1 e),h.2.2.2⟩

  let X := Bundle.one ⊗ᵦ A
  let Y := Bundle.one ⊗ᵦ B
  let P : Entries F L X Y (W ⊗ₜₛ S) :=
    fun l u k y z => M u.1 k () () *
      (ticket l u.2.1 k y.1 z.1 * f l u.2.2 k y.2 z.2)
  let Q : Entries F L X Y G :=
    fun l u k y z => ticket l u.1 k y.1 z.1 * g l u.2 k y.2 z.2
  obtain ⟨vp,hp⟩ := h.rewire (vm.tensor (vt.tensor hf)) (.symm (.left X)) (.symm (.left Y))
    (g := P) fun _ _ => .of_forall fun _ _ _ => rfl
  let : DecidableEq G.Val := fun _ _ => propDecidable _
  have hg (l u) : ∀ᶠ k in s.U, ∀ y z, Q l u k y z =
      ∑ᶠ t, if e t = some u then P l t k y z else 0 := by
    obtain ⟨v,j,t⟩ := u
    filter_upwards [eq l j t] with k hk y z
    unfold Q
    rw [hk,finsum_mul_left]
    refine finsum_inj (fun i => ((v,j,i),v,i,t)) (by intro i i'; simp) ?_ ?_
    · rintro ⟨⟨v',j',i⟩,v'',i',t'⟩ hn
      apply ite_eq_right; simp [e]
      rintro rfl rfl hh; cases hh
      exact hn ⟨_,rfl⟩
    · intro i
      rw [ite_eq_left (by simp [e])]
      simp only [P,M,ticket]
      split
      · subst v; simp
      · simp
  obtain ⟨vq,hq⟩ := h.squeeze_tag vp e (fun _ => True) erase (by simp) (by
    rintro ⟨⟨v,j,i⟩,v',i',t⟩ u _ hu
    simp [e] at hu
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hu
    change 0 + (b j + T.score t) ≤ (b j - a i) + (0 + (a i + T.score t))
    linarith) hg
  have vg : Valid p A B (.single x b ⊗ₜₛ T) g := by
    refine ⟨hf.grade,fun l u => ?_⟩
    refine ((vq.runs l (key l,u)).pull (Iso.left A).symm.route (Iso.left B).symm.route).congr ?_
    refine .of_forall fun _ _ _ => ?_
    simp [Q,ticket]; rfl
  change r.read _ _ _ ticket * _ ≤ (r.read _ _ _ ticket * _).shift _
  rw [← h.tensor vt vg, ← h.tensor vt hf]
  refine hq.trans ?_
  rw [hp,h.tensor vm (vt.tensor hf),h.constant M vm, Probe.shift_eq, mul_comm]
  exact mul_le_mul' le_rfl (Probe.scalar_mono cm)

end Reader.Law
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
