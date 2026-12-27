module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Opposite

/-!
# Duality of compensated ranks

Use mixed configurations: sections on some axes (generators via
predecessor), obstructions on the rest (generator via kernel to
successor). Change one axis at a time; to calculate any finite expression
of ranks after changing, lift along a split epi to a box before changing,
expressing preimages by lattice operations there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable {a b c d : Pole} {u v p : Pole}

section

variable {o : ℝ} {F : Net (Arc Pole) C}
  (h : Arced o F)

include h

theorem Arced.kernel_bridge (t : Tile a b c d) {g : F.obj (sec d) ⟶ F.obj (slot a b t.ab)}
    (hg : g ≫ F.go t.shift = F.go (evalLE t.cd)) :
    kernelSubobject (g ≫ F.go (connLE t.ab)) =
      imageSubobject (F.go (secLE t.cd)) ⊔ imageSubobject (F.go (secLE t.bd)) := by
  have := h.excision t
  have ker : kernelSubobject g = imageSubobject (F.go (secLE t.cd)) := by
    rw [← kernel_comp_mono _ (F.go t.shift)]
    simp only [hg,h.kernel_eval]
  have sq : F.go (secLE t.bd) ≫ g = F.go (evalLE t.ab) := by
    rw [← cancel_mono (F.go t.shift), Category.assoc, hg, F.go_go,F.go_go]
  rw [kernel_comp,h.kernel_conn,← sq,image_comp,pull_push,ker]

theorem Arced.kernel_bridge_more
    (t : Tile a b c d) {g : F.obj (sec d) ⟶ F.obj (slot a b t.ab)}
    (hg : g ≫ F.go t.shift = F.go (evalLE t.cd))
    {a' c' : Pole} (t' : Tile a' b c' d) (l : a ≤ a') (r : c ≤ c') :
    Subobject.pull (g ≫ F.go (connLE t.ab)) (kernelSubobject (F.go (obsLE l))) =
      imageSubobject (F.go (secLE t'.cd)) ⊔ imageSubobject (F.go (secLE t.bd)) := by
  rw [← kernel_comp,Category.assoc,F.go_go,
    F.go_via _ (dropLE l t'.ab) (connLE t'.ab),← Category.assoc]
  apply h.kernel_bridge t'
  rw [Category.assoc,F.go_go,F.go_via _ t.shift (dropLE r t'.cd),← Category.assoc,hg,F.go_go]

end

variable {o o' : I → ℝ} {i j : I} {s x y : I → Arc Pole}
  {F G : Net (I → Arc Pole) C}

/-- Bridge between sections and obstructions by way of this square.
Under these width conditions this is split epic (even naturally in
the other axes). -/
theorem ArcLaw.bridge (h : ArcLaw o F)
    (t : Tile a b c d) (hx : Loc i s x (sec d)) (hy : Loc i s y (obs a))
    (wb : 0 ≤ mass b + o i) (wc : 0 ≤ mass c + o i) :
    ∃ f : (axis F i).obj (sec d) ⟶ (axis F i).obj (obs a), IsSplitEpi f ∧
      ∀ {a' c' : Pole} (t' : Tile a' b c' d) (l : a ≤ a') (_ : c ≤ c'),
        Subobject.pull (slide hx hy f) (output F y i (hy.here.le.trans (obsLE l))) =
          input F x i ((secLE t'.cd).trans hx.here.ge) ⊔
          input F x i ((secLE t.bd).trans hx.here.ge) := by
  subst x; subst y
  have := (h.on_axis i).excision t
  have := ((h.on_axis i).ses_eval t.cd wc).splitEpi
  have := (h.on_axis i).conn_split t.ab wb
  let g := (axis F i).go (evalLE t.cd) ≫ inv ((axis F i).go t.shift)
  have e : g ≫ (axis F i).go t.shift = (axis F i).go (evalLE t.cd) := by simp [g]
  refine ⟨g ≫ (axis F i).go (connLE t.ab), by unfold g; infer_instance, ?_⟩
  intro a' c' t' l r
  rw [slide_put,
    output_eq ((lp i s _).turn (lp i s (obs a'))),
    input_eq ((lp i s _).turn (lp i s (sec c'))),
    input_eq ((lp i s _).turn (lp i s (sec b)))]
  exact (h i s).kernel_bridge_more t (g := g.app s) (congr_app e s) t' l r

namespace Mix
variable [Length C]

variable {B D E : I → Pole} {S T : I → Bool}

def index (S : I → Bool) (B : I → Pole) : I → Arc Pole :=
  fun i => cond (S i) (obs (B i)) (sec (B i))

theorem idx_s (B : I → Pole) (g : S i = false) : index S B i = sec (B i) := by simp [index,g]

theorem idx_o (B : I → Pole) (g : S i = true) : index S B i = obs (B i) := by simp [index,g]

section
variable (F) (S : I → Bool) (B : I → Pole)

def view : Letter I → Subobject (F.obj (index S B))
  | .bot => ⊥
  | .top => ⊤
  | .edge i hp =>
    if g : S i = false then
      input F _ i ((secLE (sub_le_self (B i) hp)).trans (idx_s B g).ge)
    else
      output F _ i ((idx_o B (by simpa using g)).le.trans (obsLE (le_add_of_nonneg_right hp)))

variable {S} {a b : Pole}

theorem view_s (g : S i = false) (hp : 0 ≤ p) (e : B i - p = a) {l : sec a ≤ index S B i} :
    view F S B (.edge i hp) = input F _ i l := by
  rw [view,_root_.dite_eq_left g]; exact input_congr F (congrArg sec e)

theorem view_o (g : S i = true) (hp : 0 ≤ p) (e : B i + p = a) {l : index S B i ≤ obs a} :
    view F S B (.edge i hp) = output F _ i l := by
  rw [view,_root_.dite_eq_right (by simp [g])]; exact output_congr F (congrArg obs e)

omit [Length C] in
theorem view_false [Length C] (B : I → Pole) :
    view F (fun _ => false) B = config (secsNet F) B := by
  funext l
  cases l with
  | top | bot => rfl
  | edge i hp =>
    rw [view,_root_.dite_eq_left rfl]
    exact (cut_secs F hp).symm

end

theorem push_away {a b : Arc Pole}
    (ne : j ≠ i) (sides : S j = T j) (e : B j = D j)
    (hx : Loc i s (index S B) a) (hy : Loc i s (index T D) b)
    (f : (axis F i).obj a ⟶ (axis F i).obj b) [IsSplitEpi f] (hp : 0 ≤ p) :
    push (slide hx hy f) (view F S B (.edge j hp)) = view F T D (.edge j hp) := by
  have same := (hx.away ne).trans (hy.away ne).symm
  cases g : S j
  · rw [view,_root_.dite_eq_left g]
    have l := (secLE (sub_le_self _ hp)).trans (idx_s B g).ge
    rw [view_s F D (sides.symm.trans g) hp (by rw [e]) (l := l.trans same.le)]
    exact push_input_slide ne hx hy f
  · rw [view,_root_.dite_eq_right (by simp [g])]
    have l := (idx_o B g).le.trans (obsLE (le_add_of_nonneg_right hp))
    rw [view_o F D (sides.symm.trans g) hp (by rw [e]) (l := same.ge.trans l)]
    exact push_output_slide ne hx hy f

def data (F : Net (I → Arc Pole) C) (S : I → Bool) : Ranks I :=
  fun B => stats (view F S B)

theorem data_false : data F (fun _ => false) = ranks (secsNet F) := by
  funext B; rw [data,view_false]; rfl

theorem step (h : ArcLaw o F)
    (si : S i = false) (ti : T i = true) (st : ∀ j, j ≠ i → S j = T j)
    (off : Off v u)
    (wb : 0 ≤ mass (B i + v) + o i) (wc : 0 ≤ mass (B i + u) + o i)
    {A : I → Pole} (ha : A i = B i + v + u)
    (ab : ∀ j, j ≠ i → A j = B j) :
    ∃ f : F.obj (index S A) ⟶ F.obj (index T B), Epi f ∧
      (kernelSubobject f =
        view F S A (.edge i off.left) ⊔ view F S A (.edge i off.right)) ∧
      (∀ {p} (hp : 0 ≤ p) (pv : p ≤ v), pull f (view F T B (.edge i hp)) =
        view F S A (.edge i (sub_nonneg.mpr pv)) ⊔ view F S A (.edge i off.right)) ∧
      (∀ {j p}, j ≠ i → ∀ (hp : 0 ≤ p), push f (view F S A (.edge j hp)) =
        view F T B (.edge j hp)) := by
  have x : Loc i (index T B) (index S A) (sec (B i + v + u)) :=
    .mk (by rw [idx_s A si,ha]) (fun j ne => by simp [index,st j ne,ab j ne])
  have y := Loc.self' (idx_o B ti)
  have t : Tile (B i) (B i + v) (B i + u) (B i + v + u) :=
    Off.tile_add (by simpa)
  obtain ⟨f,ef,k⟩ := h.bridge t x y wb wc
  refine ⟨slide x y f, inferInstance, ?_, ?_, fun ne hp =>
    push_away ne (st _ ne) (ab _ ne) x y f hp⟩
  · have e := k t le_rfl le_rfl
    rw [output_bot y.here.symm,pull_bot] at e
    rw [e]
    exact congrArg₂ (· ⊔ ·)
      (view_s F A si off.left (by rw [ha]; abel)).symm
      (view_s F A si off.right (by rw [ha]; abel)).symm
  · intro p hp pv
    have t' : Tile (B i + p) (B i + v) (B i + p + u) (B i + v + u) :=
      Off.tile_add (by
        rw [add_sub_add_left_eq_sub]
        exact off.mono_left (sub_nonneg.mpr pv) (sub_le_self _ hp))
    have l := le_add_of_nonneg_right (a := B i) hp
    have e := k t' l (add_le_add_left l u)
    rw [view_o F B ti hp rfl (l := y.here.le.trans (obsLE l)),e]
    exact congrArg₂ (· ⊔ ·)
      (view_s F A si (sub_nonneg.mpr pv) (by rw [ha]; abel)).symm
      (view_s F A si off.right (by rw [ha]; abel)).symm

theorem transfer_epi {X X' Y Y' : C} {J : Type*}
    (f : X ⟶ Y) (g : X' ⟶ Y') [Epi f] [Epi g]
    {u : I → Subobject X} {u' : I → Subobject X'}
    {v : J → Subobject Y} {v' : J → Subobject Y'}
    (e : stats u = stats u')
    (ker : Hull u u' (kernelSubobject f) (kernelSubobject g))
    (h : ∀ i, Hull u u' (pull f (v i)) (pull g (v' i))) :
    stats v = stats v' := by
  funext t
  have r : Hull u u' (pull f (t.eval v)) (pull g (t.eval v')) := by
    rw [LatTerm.map_eval _ (pull_inf f) (pull_sup f),
      LatTerm.map_eval _ (pull_inf g) (pull_sup g)]
    exact Hull.eval h _
  have k := r.equal e
  rw [size_pull,size_pull,image_epi f,image_epi g,top_inf_eq,top_inf_eq,ker.equal e] at k
  exact add_left_cancel k

theorem match_step (h : ArcLaw o F) (g : ArcLaw o' G)
    (si : S i = false) (ti : T i = true) (st : ∀ j, j ≠ i → S j = T j)
    (k : Matches o (data F S) o' (data G S)) :
    Matches o (data F T) o' (data G T) := by
  classical
  refine ⟨fun {B D} b => stats_ext fun s => ?_⟩
  let inc : Letter I → Pole
    | @Letter.edge _ _ p _ => p
    | _ => 0
  obtain ⟨z,hz⟩ := (s.image inc).exists_le
  obtain ⟨a,an,_,am⟩ := exists_anchor_nonneg (negPart_nonneg (mass (B i) + o i))
  let v := a ⊔ z
  have vn : 0 ≤ v := an.trans le_sup_left
  obtain ⟨u,off,um⟩ := fresh vn (map_nonneg mass vn)
  have wb : 0 ≤ mass (B i + v) + o i := by
    rw [width_add]
    apply neg_le_iff_add_nonneg.mp
    rw [← neg_le_neg_iff,neg_neg]
    exact le_trans (le_sup_left (b := (0:ℝ))) (am.ge.trans (mass.monotone' le_sup_left))
  have wc : 0 ≤ mass (B i + u) + o i := by rw [width_add,um,← width_add]; exact wb
  let A := put i (fun _ => (0 : Pole)) (v+u)
  have aa (E : I → Pole) : (E+A) i = E i + v + u := by simp [A,add_assoc]
  have aw (E : I → Pole) (j) (ne : j ≠ i) : (E+A) j = E j := by simp [A,ne]
  obtain ⟨f,_,kf,pf,qf⟩ := step h si ti st off wb wc (aa B) (aw B)
  obtain ⟨f',_,kf',pf',qf'⟩ := step g si ti st off
    (by rw [width_add,← b.width,← width_add]; exact wb)
    (by rw [width_add,← b.width,← width_add]; exact wc)
    (aa D) (aw D)
  have ker : Hull (view F S (B+A)) (view G S (D+A))
      (kernelSubobject f) (kernelSubobject f') := by
    rw [kf,kf']; exact (Hull.atom ..).sup (Hull.atom ..)
  rw [data,data,select_stats,select_stats]
  refine transfer_epi f f' (k.eq (b.translate A)) ker ?_
  rintro ⟨l,hl⟩
  dsimp only [Function.comp_apply]
  cases l with
  | bot => rw [view,view,pull_bot,pull_bot]; exact ker
  | top =>
    rw [view,view,pull_top,pull_top]; exact Hull.atom (view F S _) (view G S _) .top
  | @edge j p hp =>
    by_cases ne : j = i
    · subst j
      have pv : p ≤ v := (hz _ (Finset.mem_image_of_mem inc hl)).trans le_sup_right
      rw [pf hp pv,pf' hp pv]
      exact (Hull.atom ..).sup (Hull.atom ..)
    rw [← qf ne hp, ← qf' ne hp,pull_push,pull_push]
    exact ker.sup (Hull.atom ..)

theorem match_true [Finite I] (h : ArcLaw o F) (g : ArcLaw o' G)
    (k : RankEq o (secsNet F) o' (secsNet G)) :
    Matches o (data F (fun _ => true)) o' (data G (fun _ => true)) := by
  classical
  cases nonempty_fintype I
  let mode (s : Finset I) (i : I) := decide (i ∈ s)
  suffices ∀ s, Matches o (data F (mode s)) o' (data G (mode s)) by simpa [mode] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa [mode,data_false] using k
  | @insert i s hi ih =>
    exact match_step (i := i) h g (by simp [mode,hi]) (by simp [mode])
      (fun _ ne => by simp [mode,ne]) ih

theorem transfer_dual {X X' : C} {J : Type*}
    {u : I → Subobject X} {u' : I → Subobject X'}
    {v : J → Subobject (Opposite.op X)} {v' : J → Subobject (Opposite.op X')}
    (e : stats u = stats u')
    (top : Hull u u' ⊤ ⊤)
    (h : ∀ i, Hull u u' (v i).unopp (v' i).unopp) :
    stats v = stats v' := by
  have n := top.equal e
  rw [size_top,size_top] at n
  funext t
  have r : Hull u u' (t.eval v).unopp (t.eval v').unopp := by
    induction t with
    | atom => exact h _
    | inf _ _ a b =>
      rw [LatTerm.eval,LatTerm.eval,unopp_inf,unopp_inf]
      exact a.sup b
    | sup _ _ a b =>
      rw [LatTerm.eval,LatTerm.eval,unopp_sup,unopp_sup]
      exact a.inf b
  rw [stats,stats,← add_left_inj (size (t.eval v).unopp),
    size_add_size_unopp,r.equal e,size_add_size_unopp,len_op,len_op,n]

def flip : Letter I → Letter I
  | .bot => .top
  | .top => .bot
  | .edge i hp => .edge i hp

omit [Length C] in
theorem dual_view [Length C]
    (F : Net (I → Arc Pole) C) (k : Pole) (B) (l : Letter I) :
    (config (secsNet (dualNet k F)) B l).unopp =
      (by exact view F (fun _ => true) ((fun _ => k) - B) (flip l)) := by
  cases l with
  | bot => exact unopp_bot
  | top => exact unopp_top
  | @edge i p hp =>
    rw [config,cut,unopp_image,flip,view,_root_.dite_eq_right (by simp)]
    apply kernel_go_eq F
    change (fun j => obs (k - lower B i p j)) = _
    funext j
    by_cases g : j = i
    · simp [g]
      abel
    rw [lower_ne _ _ _ g,put_ne _ _ _ g]; rfl

end Mix

variable [Length C] [Finite I]

/-- Duality of compensated rank equivalence. -/
theorem Matches.dualRanks (m : RankEq o (secsNet F) o' (secsNet G))
    (h : ArcLaw o F) (g : ArcLaw o' G) (k : Pole) :
    RankEq (-o) (secsNet (dualNet k F)) (-o') (secsNet (dualNet k G)) := by
  refine ⟨fun {B D} b => ?_⟩
  have b' := b.reflect (fun _ => k)
  rw [neg_neg,neg_neg] at b'
  have e := (Mix.match_true h g m).eq b'
  refine Mix.transfer_dual e ?_ ?_
  · exact Hull.atom (Mix.view F _ _) (Mix.view G _ _) .top
  · intro i
    erw [Mix.dual_view F k B i,Mix.dual_view G k D i]
    exact Hull.atom ..

theorem ArcLaw.dual_measured (h : ArcLaw o F) {c : ℝ}
    (m : VolumeLaw o c (secsNet F)) {k : Pole} (hk : mass k = 0) :
    Measured (-o) c (secsNet (dualNet k F)) := by
  refine ⟨(h.dual hk).secs, fun B => ?_⟩
  exact (h.length m (fun i => obs (k - B i))).trans (congrArg (c * ·) (finprod_congr fun i => by
    rw [span_obs,Pi.neg_apply,map_sub,hk,
      show 0 - mass (B i) + o i = -(mass (B i) + -o i) by ring, negPart_neg]))

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
