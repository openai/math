module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound


open P3.Vol

section

private theorem uniform_by_worst {I : Type*} {J : I → Type*}
    [∀ i, Finite (J i)] (pos : ∀ i, Nonempty (J i))
    (p : ∀ i, J i → ℕ → Prop)
    (m : ∀ i j, Monotone (p i j))
    (h : ∀ j : ∀ i, J i, ∃ n, ∀ i, p i (j i) n) :
    ∃ n, ∀ i j, p i j n := by
  classical
  have point (i) (j) : ∃ n, p i j n := by
    obtain ⟨n,hn⟩ := h (Function.update (fun i => (pos i).some) i j)
    exact ⟨n,by simpa using hn i⟩
  have worst (i) : ∃ j, ∀ n, p i j n → ∀ k, p i k n := by
    obtain ⟨j,hj⟩ := Finite.exists_max (fun j => Nat.find (point i j))
    exact ⟨j,fun n h k => m i k ((hj k).trans (Nat.find_min' _ h)) (Nat.find_spec _)⟩
  choose j hj using worst
  obtain ⟨n,hn⟩ := h j
  exact ⟨n,fun i => hj i n (hn i)⟩

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] {X Y : ∀ i, C i}
  {u T w : I → ℝ}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ScaledWeight.of_finite_choices
    {J : I → Type*} [∀ i, Finite (J i)]
    (pos : ∀ i, Nonempty (J i))
    (F : ∀ i, J i → (X i ⟶ Y i))
    (h : ∀ j : ∀ i, J i, ScaledWeight u T w (fun i => F i (j i))) :
    ScaledWeight (fun x : Sigma J => u x.1) (fun x => T x.1)
      (fun x => w x.1) (fun x => F x.1 x.2) := by
  refine Exists.elim (uniform_by_worst pos (fun i j n => ∀ h, 1 ≤ h →
    ocost (F i j) (w i + scale (T i) * ((2 + Growth.id) ^ n) (|u i| + h)) ≤
      ENNReal.ofReal (Real.exp (-(scale (T i) * h)))) ?_ ?_) fun n hn =>
        ⟨_, fun x => hn x.1 x.2⟩
  · intro i j x y e hx t ht
    refine (ocost_mono _ ?_).trans (hx t ht)
    rw [Growth.pow_apply,Growth.pow_apply,Growth.add_apply]
    gcongr
    simp
    exact one_le_two.trans (le_add_of_nonneg_right (le_max_left ..))
  intro j
  obtain ⟨P,hP⟩ := h j
  obtain ⟨n,hn⟩ := P.power
  refine ⟨n,fun i t ht => (ocost_mono _ ?_).trans (hP i t ht)⟩
  gcongr
  have : 0 ≤ |u i| + t := by positivity
  simpa [this] using hn _ this

abbrev Steps (n : I → ℕ) := ∀ i, Fin (n i)
abbrev Prefix (n : I → ℕ) := ∀ i, Fin (n i+1)
def endP (n : I → ℕ) : Prefix n := fun _ => Fin.last _
def Steps.start {n : I → ℕ} (j : Steps n) : Prefix n := fun i => (j i).castSucc
def Steps.stop {n : I → ℕ} (j : Steps n) : Prefix n := fun i => (j i).succ

private theorem telescopes {n : I → ℕ} (mod : Moderate u (fun i => n i)) (pos : ∀ i, 0 < n i)
    (F : Prefix n → ∀ i, X i ⟶ Y i)
    (loc : ∀ a b i, a i = b i → F a i = F b i)
    (h : ∀ j : Steps n, ScaledWeight u T w (fun i => F j.start i - F j.stop i)) :
    ScaledWeight u T w (fun i => F 0 i - F (endP n) i) := by
  classical
  let f (i) (j : Fin (n i + 1)) := F (Function.update 0 i j) i
  have e (a : Prefix n) (i) : F a i = f i (a i) := loc _ _ _ (by simp)
  let g i (j : Fin (n i)) := f i j.castSucc - f i j.succ
  refine (ScaledWeight.sum (F:=g) (by simpa using mod)
    (.of_finite_choices (fun i => ⟨⟨0,pos i⟩⟩) g
      (fun j => (h j).congr fun i => congrArg₂ _ (e _ _) (e _ _)))).congr fun i => ?_
  dsimp only [g]
  rw [e 0,e (endP n),Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr ((Fin.sum_univ_castSucc _).symm.trans (Fin.sum_univ_succ _))

end

variable {C : Context} {W : WX C} {n : W.α → ℕ} {N : W.α → ℝ}

private lemma telescope_rep (light : W.b.Light)
    (mod : Moderate W.b.u (fun i => n i)) (pos : ∀ i, 0 < n i)
    {x y : W.arch.Cat} (f : (W.mist N).obj x ⟶ (W.mist N).obj y) (e : Prefix n → (y ⟶ y))
    (loc : ∀ a b i, a i = b i →
      (W.arch.eval i).map (e a) = (W.arch.eval i).map (e b))
    (h : ∀ j : Steps n, f ≫ (W.mist N).map (e j.start) = f ≫ (W.mist N).map (e j.stop)) :
    f ≫ (W.mist N).map (e 0) = f ≫ (W.mist N).map (e (endP n)) := by
  have : (W.mist N).Full := Arch.instFullCatExactToPrec (W.arch.atPrec N)
  obtain ⟨f,rfl⟩ := (W.mist N).map_surjective f
  simp only [← CategoryTheory.Functor.map_comp] at h ⊢
  refine (W.arch.atPrec_eq light N _ _).mpr
    (telescopes mod pos (fun k i => (W.arch.eval i).map (f ≫ e k)) ?_ ?_)
  · intro a b i eq
    rw [Functor.map_comp,Functor.map_comp,loc a b i eq]
  · exact fun j => (W.arch.atPrec_eq light N _ _).mp (h j)

variable {X Y : W.ArchSh}

def LocalReel (e : Prefix n → (Y ⟶ Y)) : Prop :=
  ∀ a b i, a i = b i → ∀ {d y} (r : RepAt Y d y),
    (W.arch.eval i).map (r.send r ((Γmap (e a)).app d)) =
      (W.arch.eval i).map (r.send r ((Γmap (e b)).app d))

lemma telescope (light : W.b.Light)
    (mod : Moderate W.b.u (fun i => n i)) (pos : ∀ i, 0 < n i)
    (hx : IsPMat W.rays X) (hy : IsPMat W.rays Y) {D}
    (f : Sat ((W.shMist N).obj X) ((W.shMist N).obj Y) D)
    {e : Prefix n → (Y ⟶ Y)} (loc : LocalReel e)
    (h : ∀ j : Steps n, f.append ((W.shMist N).map (e j.start)) =
      f.append ((W.shMist N).map (e j.stop))) :
    f.append ((W.shMist N).map (e 0)) = f.append ((W.shMist N).map (e (endP n))) := by
  refine Sat.ext_Γ_high (W.pm_shMist _ hx).toIsSheaf (W.pm_shMist _ hy).toIsSheaf ?_
  filter_upwards [hx.repr_high,(W.rays.high_shift D).eventually hy.repr_high]
    with d ⟨x,⟨rx⟩⟩ ⟨y,⟨ry⟩⟩
  let r : RepAt Y (d + D) y := ⟨ry.symm⟩
  let r' := r.viaPush (W.mist N)
  let s' := (show RepAt X d x from ⟨rx.symm⟩).viaPush (W.mist N)
  let g := s'.send r' (f.Γ.app d _ le_rfl)
  let reel k := r.send r ((Γmap (e k)).app _)
  have key k :
      s'.send r' ((f.append ((W.shMist N).map (e k))).Γ.app d _ le_rfl) =
        g ≫ (W.mist N).map (reel k) := by
    rw [Sat.Γ_append,Sat.append_app,s'.send_comp r']
    exact congrArg _ (Txn.viaTxn_send _ _ r r ((Txn.natRel_push _ (e k)).comm _))
  apply (s'.send_inj r').mp
  rw [key,key]
  exact telescope_rep light mod pos g reel (fun a b i eq => loc a b i eq r)
    fun j => by rw [← key,← key,h j]

/-! ### Locality of shades
A shade splits a sheaf according to two costs with cartesian square.
After evaluating on Γ at index i, we want it to depend only on the costs
at that index. Key device: in this evaluation, any cost slides to
any other with the same spot value; hence shade identities still hold
for the latter costs. To slide, we use that in the *ambient* frame
we can use the transaction toward this spot window, and pass the
result along quotients.
-/
section Locality

variable {T U D : Type*} [AddCommGroup T] [AddCommGroup U]
  [Preorder T] [Preorder U] [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  [Category* D] {F G : T ⥤ D} {p q : Cut T} {d : T}

private lemma slides_iso (h : Sat.Slides F d p) (e : F ≅ G) :
    Sat.Slides G d p := by
  refine ⟨(h.sat.prepend e.inv).append e.hom, Sat.Refines.ctor h.le ?_⟩
  ext x y he
  rw [Sat.relax_app,Sat.append_app,Sat.prepend_app]
  have := congrArg (fun f => f.app x y he) h.refines.eq_relax
  simp only [Sat.relax_app,Sat.id_app] at this
  rw [this,Category.assoc,e.hom.naturality]
  exact (e.app x).inv_hom_id_assoc _

private lemma slides_precomp (τ : TMap T U) (Y : U ⥤ D)
    (h : τ.cut p ≤ τ.cut q) :
    Sat.Slides (τ.functor ⋙ Y) (q.val - p.val) p := by
  have pr : 0 ≤ τ.lin (q.val - p.val) := by rw [map_sub]; exact sub_nonneg.mpr h
  refine ⟨{
    app := fun x y he => Y.map (homOfLE
      (((le_add_of_nonneg_right pr).trans (τ.add x _).ge).trans
        (τ.functor.map (homOfLE he)).le))
    pre := fun _ _ => (Y.map_comp ..).symm
    post := fun _ _ => (Y.map_comp ..).symm
  }, Sat.Refines.ctor (by rw [sub_add_cancel]; exact q.property) (Sat.ext' (fun _ => rfl))⟩

private lemma dark_slide [Preadditive D] (s : Sat.Slides G (q.val - p.val) p)
    {X : D} {f : X ⟶ G.obj d} (h : Dark G p f) : Dark G q f := by
  have z := (h.sat s.sat le_rfl).eq_of_le (y := d + q.val)
    (homOfLE (add_le_add_right (sub_le_self _ p.property) _))
    (by rw [add_assoc,sub_add_cancel])
  rw [Category.assoc,
    (s.refines _ _ le_rfl).post_eq _ (by rw [add_assoc,sub_add_cancel])] at z
  exact z

end Locality

variable {p q : Cut W.T}

private lemma ambient_slides {V : WX C} (s : W.Step V)
    {w} (hw : W.Valid w) (h : s.tm.cut p ≤ s.tm.cut q) :
    Sat.Slides ((Sh.push (Obj.change s.archPass.p)).obj
      (W.shArch.obj (W.XG (.rat _) w))) (q.val - p.val) p := by
  have hx := W.isPMatG (.rat _) hw
  have hy := V.isPMatG (.rat _) (s.valid hw)
  have ha := ((W.pm_shArch hx).change s.archPass.p).toIsSheaf
  let tx := s.txnArch (s.txnToG _ hw rfl) hx hy
  have hg := slides_iso (slides_precomp _ _ h)
    (tx.iso.symm ≪≫ (Txn.push _ _).iso)
  change Sat.Slides (Γ _) _ _ at hg
  obtain ⟨f,e⟩ := ha.sat_lift ha hg.sat
  refine ⟨f,Sat.Refines.ctor hg.le (Sat.ext_Γ_high ha ha ?_)⟩
  rw [Sat.Γ_relax,Sat.Γ_relax,Sat.Γ_id,e,hg.refines.eq_relax]
  exact .of_forall (fun _ => rfl)

private lemma slot_slides {V : WX C} (s : W.Step V)
    (x : W.Tray) (hw : W.Valid x.w)
    (h : s.tm.cut p ≤ s.tm.cut q) :
    Sat.Slides (Γ x.slotArch ⋙ Obj.change s.archPass.p) (q.val - p.val) p := by
  let F := Obj.change s.archPass.p
  have g : Sat.Slides ((Sh.push F).obj x.slotArch) _ _ :=
    slides_iso ((ambient_slides s hw h).qslot x.ps)
      ((Sh.pushSlot ..).symm ≪≫ (Sh.push F).mapIso (Sh.pushSlot ..).symm)
  exact slides_iso (g.map (P2.sections _ _)) (Txn.push F _).iso.symm

/-- Locality of any CRT projector after evaluation depends only on
the two cuts at that index. Even on an arbitrary further slot; no
regularity required. -/
theorem shade_local (x : W.Tray) (hw : W.Valid x.w)
    {e e' : x.slotArch ⟶ x.slotArch} {p' q'}
    (sq : CartSq x.slotArch p q)
    (h : Shade p q e) (h' : Shade p' q' e')
    (i : W.α)
    (hp : (W.spotStep i).tm.cut p' ≤ (W.spotStep i).tm.cut p)
    (hq : (W.spotStep i).tm.cut q' ≤ (W.spotStep i).tm.cut q)
    {d y} (r : RepAt x.slotArch d y) :
    (W.arch.eval i).map (r.send r ((Γmap e).app d)) =
      (W.arch.eval i).map (r.send r ((Γmap e').app d)) := by
  let s := W.spotStep i
  let F := Obj.change s.archPass.p
  have t := sq.sections.map F
  have k := h'.sections.map F
  have v : F.map ((Γmap e).app d) = F.map ((Γmap e').app d) :=
    NatTrans.congr_app ((h.sections.map F).eq
      ⟨fun _ => dark_slide (slot_slides s x hw hp) (k.left _),
        fun _ => dark_slide (slot_slides s x hw hq) (k.right _)⟩ t t) d
  have w : s.archPass.p.map (r.send r ((Γmap e).app d)) =
      s.archPass.p.map (r.send r ((Γmap e').app d)) := by
    rw [← RepBy.change_send,← RepBy.change_send,v]
  exact congrArg ((W.spot i).arch.eval ()).map w

/-! ## Precision CRT with moderately many pieces -/

section
variable {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* D] [Abelian D]
  {F G : T ⥤ D} {a} {p q k : Cut T}

private lemma append_zero_of_dark {f : Sat F G a}
    (test : f.append (QSlot.π G [k]) = 0)
    (e : G ⟶ G) (h : ∀ d, Dark G k (e.app d)) :
    f.append e = 0 := by
  ext x y le
  have dies : QSlot.Kills G [k] (e.app y) := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact (e.naturality _).trans ((h _).eq_of_le _ (sub_add_cancel ..).le)
  obtain ⟨b,hb⟩ := (QSlot.π_isProjection ..).factors _ dies
  rw [Sat.append_app,← hb,← Category.assoc,← Sat.append_app,test,
    Sat.zero_app,zero_comp,Sat.zero_app]

private lemma dark_difference {e e' : G ⟶ G}
    (sq : CartSq G p q)
    (h : Shade p q e) (g : Shade (p + k) q e') (d) :
    Dark G k ((e-e').app d) := by
  refine Dark.both ?_ ?_ sq
  · rw [add_comm]
    exact ((h.left d).mono (show p.val ≤ p.val + k.val from
      le_add_of_nonneg_right k.property)).sub (g.left d)
  · have a := (g.right d).sub (h.right d)
    rw [sub_sub_sub_cancel_left] at a
    exact a.mono (show q.val ≤ k.val + q.val from le_add_of_nonneg_left k.property)
end

/-- Precision CRT. The output slot has a killing cut t. We test vanishing
after quotienting further by small cuts k_j in a moderate decomposition,
given here as consecutive differences of left parts L. `R` complementary.
`L 0` is allowed nonempty to accommodate a fixed initial cost.
The tests are for every choice j of one of the steps; n strictly positive. -/
theorem crt (light : W.b.Light)
    (mod : Moderate W.b.u (fun i => n i)) (pos : ∀ i, 0 < n i)
    (hx : IsPMat W.rays X)
    (y : W.Tray) (hy : IsPMat W.rays y.slotArch) (hw : W.Valid y.w)
    {t} (kill : QSlot.Killed y.slotArch t)
    (L R : Prefix n → Cut W.T)
    (add : ∀ a, L a + R a = t)
    (last : R (endP n) = 0)
    (localL : ∀ a b i, a i = b i →
      (W.spotStep i).tm.cut (L a) = (W.spotStep i).tm.cut (L b))
    (sq : ∀ a, CartSq y.slotArch (L a) (R a))
    {d} (f : Sat ((W.shMist N).obj X) (y.slotPrec N) d)
    (init : f.append (QSlot.π (y.slotPrec N) [L 0]) = 0)
    (step : ∀ j : Steps n, ∃ k,
      L j.stop = L j.start + k ∧ f.append (QSlot.π (y.slotPrec N) [k]) = 0) :
    f = 0 := by
  choose e shade using fun a => (sq a).exists_shade (by rw [add]; exact kill)
  have loc : LocalReel e := by
    intro a b i eq _ _ r
    have cut_add (u v : Cut W.T) :
        (W.spotStep i).tm.cut (u + v) = (W.spotStep i).tm.cut u + (W.spotStep i).tm.cut v :=
      (W.spotStep i).tm.cut.toAddMonoidHom.map_add' u v
    exact shade_local y hw (sq a) (shade a) (shade b) i (localL _ _ _ eq).ge
      (le_of_eq (add_left_cancel (by rw [← cut_add, add, ← add a, cut_add, localL a b i eq]))) r
  rw [show f = f.append ((W.shMist N).map (e (endP n))) from by
    have he := shade (endP n)
    rw [last] at he
    ext1
    rw [he.of_zero_right,CategoryTheory.Functor.map_id,Sat.append_app,
      NatTrans.id_app,Category.comp_id]]
  refine (telescope light mod pos hx hy f loc ?_).symm.trans
    (append_zero_of_dark init _ ((shade 0).push _).left)
  intro j
  obtain ⟨k,hk,test⟩ := step j
  have le : R j.stop ≤ R j.start := by
    have u := add j.stop
    rw [hk,add_assoc,← add j.start,add_right_inj] at u
    rw [← u]
    exact show (R j.stop).val ≤ k.val + _ from le_add_of_nonneg_left k.property
  have z := dark_difference (sq j.start) (shade j.start) ((shade j.stop).mono hk.le le)
  have h := append_zero_of_dark test ((W.shMist N).map (e j.start - e j.stop))
    (fun d => (z d).map _)
  rw [Functor.map_sub] at h
  ext1 x y l
  rw [Sat.append_app,Sat.append_app,← sub_eq_zero,← Preadditive.comp_sub,
    ← NatTrans.app_sub,← Sat.append_app,h,Sat.zero_app]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
