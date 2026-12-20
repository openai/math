module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.ResTest

/-!
# Compatible tuples as a limit object

A general concrete criterion (exactly the compatible tuples and finitely
many coordinates detect equality). And the finite case: realization as
kernel of a test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {W : Grid T C} {A : HMat ℕ}
variable {d e : Face → Prop} {x y : Face → C.El}
  {F G : Face} {X Y : C.Ob} {p q : Face → C.Arr}


theorem Compatible.restrict (h : W.Compatible d A x) (s : e ≤ d) :
    W.Compatible e A x where
  mem f := h.mem (s _ f)
  res f g := h.res (s _ f) (s _ g)

namespace IsLimit

theorem compatible (l : W.IsLimit d A X p) (x : C.El) :
    W.Compatible d A (fun F => p F x) where
  mem f := (l.on f).apply_mem x
  res f g r := by rw [← Arr.comp_apply, l.res f g r]

/-- Concrete criterion with finite detectability. -/
theorem of_concrete (b : Finset Face) (sub : ∀ F ∈ b, d F)
    (typed : ∀ ⦃F G⦄, d F → d G → G.Refines F →
      W.res F G A :ₒ W.X F A ⟶ W.X G A)
    (on : ∀ ⦃F⦄, d F → p F :ₒ X ⟶ W.X F A)
    (cone : ∀ x ∈ X.full, W.Compatible d A (fun F => p F x))
    (ext : ∀ ⦃x y⦄, x ∈ X.full → y ∈ X.full → (∀ F ∈ b, p F x = p F y) → x = y)
    (lift : ∀ ⦃y⦄, W.Compatible d A y → ∃ x ∈ X.full, ∀ ⦃F⦄, d F → p F x = y F) :
    W.IsLimit d A X p where
  on f := on f
  res f g r := ((typed f g r).comp (on f)).ext (on g)
    (fun x hx => by rw [Arr.comp_apply, (cone x hx).res f g r])
  ext hx hy h := ext hx hy fun _ f => h (sub _ f)
  lift h := lift h
  lift_arr {Y q} qon qr := by
    let s := Sheet.stack (fun i : b => W.X i A)
    let u := s.lift X (fun i => p i)
    let v := s.lift Y (fun i => q i)
    have up i x : s.pr i (u x) = p i x :=
      s.pr_lift_apply (fun j => on (sub _ j.2)) i x
    have vq i y : s.pr i (v y) = q i y :=
      s.pr_lift_apply (fun j => qon (sub _ j.2)) i y
    have mu : u.Mono := by
      rw [Arr.mono_iff]
      intro x hx h
      exact ext hx X.full.zero_mem fun F f => by
        simpa only [up, map_zero] using congrArg (s.pr ⟨F,f⟩) h
    have lift' y : ∃ x ∈ X.full, (∀ ⦃F⦄, d F → p F x = q F y) ∧ u x = v y := by
      obtain ⟨x, hx, h⟩ := lift ⟨fun f => (qon f).apply_mem y,
        fun f g r => by rw [← Arr.comp_apply, qr f g r]⟩
      exact ⟨x, hx, h, s.el_ext (u.apply_mem _) (v.apply_mem _)
        (fun i => by rw [up, vq, h (sub _ i.2)])⟩
    have le : v.im ≤ u.im := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := Arr.mem_im.mp hz
      obtain ⟨x, _, _, e⟩ := lift' y
      exact e ▸ u.apply_mem_im x
    obtain ⟨k, ko, uk⟩ := (Arr.exists_comp_eq_iff (f := v) mu rfl).mpr le
    refine ⟨k, ko, fun F f => ((on f).comp ko).ext (qon f) (fun y _ => ?_)⟩
    obtain ⟨x, hx, h, e⟩ := lift' y
    have eq : k y = x := mu.inj (ko.apply_mem y) hx (by rw [← Arr.comp_apply, uk, e])
    rw [Arr.comp_apply, eq]
    exact h f

end IsLimit

/-- Coordinates in `d` determine any compatible tuple on `e`. -/
def Determines (W : Grid T C) (A : HMat ℕ) (d e : Face → Prop) : Prop :=
  ∀ ⦃x y⦄, W.Compatible e A x → W.Compatible e A y →
    (∀ ⦃F⦄, d F → x F = y F) → ∀ ⦃G⦄, e G → x G = y G

theorem Determines.trans {f : Face → Prop}
    (h : W.Determines A d e) (k : W.Determines A e f) (s : e ≤ f) :
    W.Determines A d f :=
  fun _ _ x y j => k x y (h (x.restrict s) (y.restrict s) j)

theorem Determines.refl : W.Determines A d d :=
  fun _ _ _ _ h => h

namespace IsLimit

theorem ext_of (l : W.IsLimit e A X p) (h : W.Determines A d e)
    {x y : C.El} (hx : x ∈ X.full) (hy : y ∈ X.full)
    (he : ∀ ⦃F⦄, d F → p F x = p F y) : x = y :=
  l.ext hx hy (h (l.compatible x) (l.compatible y) he)

theorem embedding (l : W.IsLimit d A X p) (k : W.IsLimit e A Y q)
    (s : d ≤ e) (h : W.Determines A d e) :
    ∃ i, (i :ₒ Y ⟶ X) ∧ i.Mono ∧ ∀ ⦃F⦄, d F → ∀ y : C.El, p F (i y) = q F y := by
  obtain ⟨i, io, e⟩ := l.lift_arr (fun _ f => k.on (s _ f))
    (fun _ _ f g => k.res (s _ f) (s _ g))
  refine ⟨i, io, ?_, fun _ f y => by rw [← Arr.comp_apply, e f]⟩
  rw [Arr.mono_iff, io.src]
  exact fun _ hy z => k.ext_of h hy Y.full.zero_mem
    (fun F f => by rw [← e f, Arr.comp_apply, z, map_zero, map_zero])

theorem rk_ge [C.Length] (l : W.IsLimit d A X p) (k : W.IsLimit e A Y q)
    (s : d ≤ e) (h : W.Determines A d e) : Y.rk ≤ X.rk := by
  obtain ⟨_, io, m, _⟩ := l.embedding k s h
  simpa only [io.src, io.tgt] using m.rk_le

theorem rk_eq [C.Length] (l : W.IsLimit d A X p) (k : W.IsLimit d A Y q) :
    X.rk = Y.rk :=
  (k.rk_ge l le_rfl .refl).antisymm (l.rk_ge k le_rfl .refl)

end IsLimit

/-- Compatibility test on a finite set of nodes. -/
def equations (b : Finset Face) : ResTest where
  α := b
  β := {e : b × b // e.2.val.Refines e.1.val ∧ e.1 ≠ e.2}
  src i := i
  tgt e := e.val.2
  coef e i := if i = e.val.1 then .pos else if i = e.val.2 then .neg else .zero

namespace Equations

variable {b : Finset Face} {D : GridDom}

theorem valid (h : ∀ F ∈ b, d F) : (equations b).Valid d where
  src i := h _ i.2
  tgt e := h _ e.val.2.2
  refines {e i} c := by
    by_cases fst : i = e.val.1
    · exact fst ▸ e.property.1
    by_cases snd : i = e.val.2
    · exact snd ▸ Face.Refines.refl _
    exact (c (ite_eq_right fst |>.trans (ite_eq_right snd))).elim

variable [C.Linear KB] (w : W.Laws D) (h : ∀ F ∈ b, D.Node F) (a : D.Valid A)

local notation "τ" => equations b


local notation "S" => ResTest.domain τ W A
local notation "V" => ResTest.range τ W A

include w h a

private theorem row (e : (τ).β) (x : C.El) :
    (V).pr e ((τ).matrix W A x) =
      W.res e.val.1 e.val.2 A ((S).pr e.val.1 x) - (S).pr e.val.2 x := by
  let i : (τ).α := e.val.1
  let j : (τ).α := e.val.2
  have ne : i ≠ j := e.property.2
  let := Fintype.ofFinite (τ).α
  rw [ResTest.matrix, (S).pr_mat_apply (V) ((valid h).entry_on w.typed a)]
  rw [← Finset.sum_subset (s₁ := {i,j}) (Finset.subset_univ _),
    Finset.sum_pair ne]
  · have ci : (τ).coef e i = .pos := ite_eq_left rfl
    have cj : (τ).coef e j = .neg := (ite_eq_right ne.symm).trans (ite_eq_left rfl)
    simp only [ResTest.entry, ci, cj, Arr.neg_apply]
    have tt : (τ).tgt e = (τ).src j := rfl
    have mem : (S).pr j x ∈ (W.X ((τ).src j) A).full := (S).pr_mem j x
    rw [tt, w.res_self ((valid h).src j) a, Ob.id_apply mem]
    exact (sub_eq_add_neg ..).symm
  intro k _ hk
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have ck : (τ).coef e k = .zero := (ite_eq_right hk.1).trans (ite_eq_right hk.2)
  simp [ResTest.entry, ck]

local notation "U" => ResTest.ker τ W A

private theorem pack_mem (hx : W.Compatible (· ∈ b) A x) :
    (S).pack (fun i => x i.val) ∈ U := by
  refine Arr.mem_ker.mpr ⟨(S).pack_mem _, (V).el_ext ((τ).matrix W A |>.apply_mem _)
    (V).total.full.zero_mem (fun e => ?_)⟩
  have mem (i : (τ).α) : x i.val ∈ ((S).part i).full := hx.mem i.2
  rw [row w h a, map_zero, sub_eq_zero, (S).pr_pack_of_mem mem, (S).pr_pack_of_mem mem]
  exact hx.res e.val.1.2 e.val.2.2 e.property.1

private theorem res_pr {x : C.El} (hx : x ∈ U) (i j : b) (r : j.val.Refines i.val) :
    W.res i j A ((S).pr i x) = (S).pr j x := by
  by_cases eq : i = j
  · subst j
    rw [w.res_self (h _ i.2) a]
    exact Ob.id_apply ((S).pr_mem i x)
  have z := row w h a ⟨(i,j), r, eq⟩ x
  rw [(Arr.mem_ker.mp hx).2, map_zero] at z
  exact sub_eq_zero.mp z.symm


/-- Solving a finite compatibility problem via its restriction test. -/
theorem solve [C.Length] [C.Reg] :
    ∃ X p, W.IsLimit (· ∈ b) A X p ∧ X.rk = (τ).len W A := by
  let k := (S).total.incl (U)
  let X := (S).total.sub (U)
  have ko : k :ₒ X ⟶ (S).total := Ob.incl_on ..
  have m : k.Mono := Ob.mono_incl ..
  let p F := if f : F ∈ b then (S).pr ⟨F,f⟩ ⊚ k else k
  have ev {F} (f : F ∈ b) x : p F x = (S).pr ⟨F,f⟩ (k x) := by simp [p, f, Arr.comp_apply]
  refine ⟨X, p, IsLimit.of_concrete b (fun _ f => f)
    (fun _ _ f g r => w.res_on (h _ f) (h _ g) r a)
    ?_ ?_ ?_ ?_, Ob.rk_sub ((τ).ker_le ..)⟩
  · intro F f
    simp only [p, dite_eq_left f]
    exact ((S).pr_on _).comp ko
  · intro x _
    refine ⟨fun f => ?_, fun f g r => ?_⟩
    · rw [ev f]
      exact (S).pr_mem ⟨_,f⟩ _
    · rw [ev f, ev g]
      exact res_pr w h a (Ob.incl_apply_mem (S).total _ x) ⟨_,f⟩ ⟨_,g⟩ r
  · intro x y hx hy eq
    refine m.inj hx hy ((S).el_ext (ko.apply_mem x) (ko.apply_mem y) (fun i => ?_))
    exact (ev i.2 _).symm.trans ((eq _ i.2).trans (ev i.2 _))
  · intro y hy
    have pm := pack_mem w h a hy
    have im : k.im = U := Ob.im_incl ((τ).ker_le ..)
    obtain ⟨x, hx, eq⟩ := Arr.mem_im.mp (im.symm ▸ pm)
    refine ⟨x, hx, fun F f => ?_⟩
    rw [ev f, eq]
    exact (S).pr_pack_of_mem (fun i => hy.mem i.2) ⟨_,f⟩

end Equations

open Filter Topology OAI.NumberTheory.HeckeWeil.AR


/-- Limit along a chain of finite sets such that tuples are determined
by the first stage. -/
theorem limit_chain [C.Length] [C.Complete] [C.HonestMeets] [C.Reg]
    {b : ℕ → Finset Face} {X : ℕ → C.Ob} {p : ℕ → Face → C.Arr}
    (typed : ∀ ⦃F G⦄, d F → d G → G.Refines F →
      W.res F G A :ₒ W.X F A ⟶ W.X G A)
    (mem : ∀ F, d F ↔ ∃ n, F ∈ b n) (inc : Monotone b)
    (det : ∀ n, W.Determines A (· ∈ b 0) (· ∈ b n))
    (lim : ∀ n, W.IsLimit (· ∈ b n) A (X n) (p n)) :
    ∃ Y q, W.IsLimit d A Y q ∧ Tendsto (fun n => (X n).rk) atTop (𝓝 Y.rk) := by
  have sub {n m} (le : n ≤ m) : (· ∈ b n) ≤ (· ∈ b m) := fun _ f => inc le f
  choose i io mono ev using fun n => (lim 0).embedding (lim n) (sub (Nat.zero_le n)) (det n)
  have project (n) {y} (hy : W.Compatible (· ∈ b n) A y)
      {z} (hz : z ∈ (X 0).full) (eq : ∀ ⦃F⦄, F ∈ b 0 → p 0 F z = y F) :
      z ∈ (i n).im := by
    obtain ⟨x, _, e⟩ := (lim n).lift hy
    have iz := (lim 0).ext ((io n).apply_mem x) hz (fun _ f => by
      rw [ev n f, eq f, e (inc (Nat.zero_le n) f)])
    exact iz ▸ (i n).apply_mem_im x
  have anti : Antitone (fun n => (i n).im) := by
    intro n m le z hz
    obtain ⟨x, _, rfl⟩ := Arr.mem_im.mp hz
    exact project n (((lim m).compatible x).restrict (sub le)) ((io m).apply_mem x)
      (fun _ f => ev m f x)
  let U := meets (X 0).full (fun n => (i n).im)
  let Y := (X 0).sub U
  have u : U ≤ (X 0).full := meets_le_self ..
  have t : Tendsto (fun n => (X n).rk) atTop (𝓝 Y.rk) := by
    have eq : U = ⨅ n, (i n).im := by
      rw [show U = _ from meets_eq _ _, inf_eq_right]
      exact (ciInf_le (by bddDefault) 0).trans ((io 0).tgt ▸ (i 0).im_le_full)
    rw [show Y.rk = len U from Ob.rk_sub u, eq]
    refine ((continuous_len.tendsto _).comp (tendsto_atTop_ciInf anti (by bddDefault))).congr ?_
    intro n
    rw [Function.comp_apply, Arr.len_im, Arr.mono_iff_len.mp (mono n), (io n).src]

  let k := (X 0).incl U
  have ko : k :ₒ Y ⟶ X 0 := Ob.incl_on ..
  have ki : k.im = U := Ob.im_incl u
  let j n := k.into (i n)
  have jo n : j n :ₒ Y ⟶ X n :=
    ⟨(k.src_into _).trans ko.src, (k.tgt_into _).trans (io n).src⟩
  have ij n x : i n (j n x) = k x :=
    Arr.apply_into_apply (mono n) (ko.tgt.trans (io n).tgt.symm)
      (ki.le.trans (meets_le _ _ n)) x

  have base (n) {F} (f : F ∈ b 0) (x : C.El) :
      p n F (j n x) = p 0 F (k x) := by rw [← ev n f, ij]
  have align {n m} (le : n ≤ m) {F} (f : F ∈ b n) (x : C.El) :
      p n F (j n x) = p m F (j m x) :=
    det n ((lim n).compatible _) (((lim m).compatible _).restrict (sub le))
      (fun _ g => (base n g _).trans (base m g _).symm) f
  choose idx pick using (show ∀ F, ∃ n, d F → F ∈ b n from fun F => by
    by_cases f : d F
    · obtain ⟨n,h⟩ := (mem F).mp f
      exact ⟨n, fun _ => h⟩
    · exact ⟨0, fun g => (f g).elim⟩)
  let q F := p (idx F) F ⊚ j (idx F)
  have qo {F} (f : d F) : q F :ₒ Y ⟶ W.X F A :=
    ((lim _).on (pick F f)).comp (jo _)
  have bd {n} : (· ∈ b n) ≤ d := fun _ f => (mem _).mpr ⟨n,f⟩
  have local_eq {n F} (f : F ∈ b n) (x : C.El) : q F x = p n F (j n x) := by
    unfold q
    rw [Arr.comp_apply]
    rcases le_total (idx F) n with le|le
    · exact align le (pick _ (bd _ f)) x
    · exact (align le f x).symm

  refine ⟨Y, q, IsLimit.of_concrete (b 0) bd typed (fun _ f => qo f) ?_ ?_ ?_, t⟩
  · intro x _
    refine ⟨fun f => (qo f).apply_mem x, ?_⟩
    intro F G f g r
    have ff := inc (le_max_left _ (idx G)) (pick F f)
    have gg := inc (le_max_right (idx F) _) (pick G g)
    rw [local_eq ff, local_eq gg]
    exact ((lim _).compatible _).res ff gg r
  · intro x y hx hy eq
    have mk : k.Mono := Ob.mono_incl ..
    refine mk.inj hx hy ((lim 0).ext (ko.apply_mem x) (ko.apply_mem y) ?_)
    intro F f
    specialize eq F f
    rwa [local_eq f, local_eq f, base _ f, base _ f] at eq
  · intro y hy
    obtain ⟨z, hz, e⟩ := (lim 0).lift (hy.restrict bd)
    have im : z ∈ k.im := by
      rw [ki]
      exact ((X 0).mem_meets_of_honest).mpr
        ⟨hz, fun n => project n (hy.restrict bd) hz e⟩
    obtain ⟨x, hx, kx⟩ := Arr.mem_im.mp im
    refine ⟨x, hx, fun F f => ?_⟩
    obtain ⟨n,g⟩ := (mem _).mp f
    rw [local_eq g]
    exact det n ((lim n).compatible _) (hy.restrict bd)
      (fun B b => by rw [base n b, kx, e b]) g

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
