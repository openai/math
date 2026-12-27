module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Diode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Lane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Sensor detection for assembly

Relate separators via transaction. Transfer the vanishing of a weighted sum
of assembly packets from sensors to exact arch slots, multiplying by tints.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Sonar

open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat Time BSD.Bound
open scoped Cut

variable {ι : Type*} [Fintype ι]

section

variable {I J T U C D : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {P : Panel ι T} {Q : Panel ι U}
variable {Y : Deck T (Chart I ⥤ C)} {Z : Deck U (Chart J ⥤ D)}
variable {F : C ⥤ D} [F.Additive] {τ : TMap T U}

private theorem rel_sep (A : P.Split Y) (B : Q.Split Z)
    {h : Txn F τ (Y.slot [P.page]) (Z.slot [Q.page])}
    {t : ∀ j, Txn F τ (Y.slot [P.leaf j]) (Z.slot [Q.leaf j])}
    (r : ∀ j, h.NatRel (t j) (Y.drop (P.read j)) (Z.drop (Q.read j)))
    (fee : Txn.Fee τ τ (P.fee : T) (Q.fee : U)) (j : ι) :
    (t j).Rel h (A.sep j) (B.sep j) := by
  have : (sections I C).Additive := by
    unfold sections
    exact Functor.additive_of_preserves_binary_products _
  have : (sections J D).Additive := by
    unfold sections
    exact Functor.additive_of_preserves_binary_products _
  refine ⟨fee, fun x y l => B.map_joint (sections J D) _ _ (fun i => ?_)⟩
  change _ ≫ (Γmap (Z.drop _)).app _ = _ ≫ (Γmap (Z.drop _)).app _
  rw [Category.assoc, Category.assoc, ← (r i).comm, ← F.map_comp_assoc, Sat.Γ_app, Sat.Γ_app]
  change F.map (_ ≫ (sections I C).map _) ≫ _ = _ ≫ _ ≫ (sections J D).map _
  erw [← (sections I C).map_comp, ← (sections J D).map_comp]
  by_cases e : j = i
  · subst i
    rw [A.hit, B.hit]
    exact (t j).naturality _
  · rw [A.miss e, B.miss e]
    erw [(sections I C).map_zero, (sections J D).map_zero, F.map_zero, zero_comp, comp_zero]

private theorem rel_packet (A : P.Split Y) (B : Q.Split Z)
    {X : Deck T (Chart I ⥤ C)} {X' : Deck U (Chart J ⥤ D)}
    (j : ι) {k : Cut T} {k' : Cut U}
    {a : Txn F τ (X.slot [P.page]) (X'.slot [Q.page])}
    {b : Txn F τ (X.slot [P.leaf j]) (X'.slot [Q.leaf j])}
    {h : Txn F τ (Y.slot [P.page]) (Z.slot [Q.page])}
    {t : ∀ i, Txn F τ (Y.slot [P.leaf i]) (Z.slot [Q.leaf i])}
    {u : Txn F τ (Y.slot [P.page,k]) (Z.slot [Q.page,k'])}
    (size : Txn.Fee τ τ (P.fee : T) (Q.fee : U))
    (ab : a.NatRel b (X.drop (P.read j)) (X'.drop (Q.read j)))
    (ht : ∀ i, h.NatRel (t i) (Y.drop (P.read i)) (Z.drop (Q.read i)))
    (hu : h.NatRel u (Y.drop .head) (Z.drop .head))
    {d e} {f : Sat (X.slot [P.leaf j]) (Y.slot [P.leaf j]) d}
    {g : Sat (X'.slot [Q.leaf j]) (Z.slot [Q.leaf j]) e}
    (fg : b.Rel (t j) f g) :
    a.Rel u (A.packet k j f) (B.packet k' j g) :=
  ((fg.comp (rel_sep A B ht size j)).prepend ab).append hu

omit [LinearOrder I] [Finite I] in
private theorem emit (G : C ⥤ D) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X : Deck T (Chart I ⥤ C)} (A : P.Split Y) (k : Cut T) {d : T}
    (f : ∀ j, Sat (X.slot [P.leaf j]) (Y.slot [P.leaf j]) d)
    (a : ∀ j, (Y.push G).slot [P.leaf j] ⟶ (Y.push G).slot [P.leaf j])
    (b : ι → ((Y.push G).slot [P.page,k] ⟶ (Y.push G).slot [P.page,k]))
    (slide : ∀ j, ∀ g : Sat ((Y.push G).slot [P.leaf j]) ((Y.push G).slot [P.page,k]) P.fee,
      g.prepend (a j) = g.append (b j)) :
    ((A.push G).assemble (X:=X.push G) (fun j => ((f j).push G).append (a j))).append
      ((Y.push G).drop .head) = ∑ j, ((A.packet k j (f j)).push G).append (b j) := by
  refine Sat.ext fun x y h => ?_
  rw [Sat.append_app, Panel.Split.assemble, Sat.sum_app, Preadditive.sum_comp, Sat.sum_app]
  refine Finset.sum_congr rfl fun j _ => ?_
  have q : x + d + P.fee ≤ y := by rwa [add_assoc]
  have s := congrArg (fun g => g.app _ y q)
    (slide j (((A.push G).sep j).append ((Y.push G).drop .head)))
  simp only [Sat.prepend_app, Sat.append_app] at s
  simp only [Sat.prepend_app, Sat.comp_app', Sat.append_app, Category.assoc]
  rw [s]
  let H := (Functor.whiskeringRight (Chart I) C D).obj G
  change _ = H.map ((A.packet k j (f j)).app x y h) ≫ _
  rw [Panel.Split.packet, Sat.append_app, Sat.prepend_app, Sat.comp_app', H.map_comp,
    H.map_comp, H.map_comp]
  simp only [Category.assoc]
  rfl

end

variable {C : Context} {W : WX C}
variable {x y : W.α → Wrd W.I}

public abbrev base (x : W.α → Wrd W.I) := Deck.plain (W.station.X x)
public abbrev ping (s : W.Probe) (x : W.α → Wrd W.I) :=
  Deck.plain (s.sense.X (x s.i))

variable {ps qs : List (Cut W.T)} {a b d : W.T}

private theorem glass_drop (e : Press ps qs) :
    (W.window (.rat _) ps x).NatRel (W.window (.rat _) qs x)
      ((base x).drop e) ((earth W x).drop e) := by
  rw [show (earth W x).drop e =
      WX.castMap (.clear _) (Glass.rat C.R) ((base x).drop e) from
    (WX.castMap_res (x:=x) (.clear _) (Glass.rat C.R) (e.restrict _)).symm]
  exact (W.shelf ps x).rel_castHom (W.shelf qs x) (.clear _) (Glass.rat C.R) _

open Log
private abbrev hull (W : WX C) :=
  (Glaze.Chg.pushVP (Glass.rat _) W) ⋙ W.toArch

private lemma jointly {X Y : House C.R W.b W.B} (i) (p) (f g : X ⟶ Y)
    (e : ∀ n, (Sonde.change ⟨i,p,n⟩).map f = (Sonde.change ⟨i,p,n⟩).map g) :
    f.raw i = g.raw i := by
  have h : (VP.evalOver i).map f = (VP.evalOver i).map g :=
    (C.R.refine p).jointly_point ((W.B i).map phy) e
  exact congrArg (fun k => k.raw) h

private lemma reflect {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (r : A ≌ B) (e : A ⥤ D) {X Y : A} {f g : X ⟶ Y}
    (h : e.map f = e.map g) :
    (r.inverse ⋙ e).map (r.functor.map f) = (r.inverse ⋙ e).map (r.functor.map g) := by
  change e.map ((r.functor ⋙ r.inverse).map f) = e.map ((r.functor ⋙ r.inverse).map g)
  rw [← cancel_epi (e.map (r.unitIso.hom.app X)), ← e.map_comp, ← e.map_comp,
    ← r.unitIso.hom.naturality, ← r.unitIso.hom.naturality,e.map_comp,e.map_comp]
  exact congrArg (· ≫ e.map (r.unitIso.hom.app Y)) h

private lemma raw_sky (i) {X Y : House C.R W.b W.B} (f g : X ⟶ Y)
    (h : f.raw i = g.raw i) :
    (W.arch.eval i).map ((hull W).map f) = (W.arch.eval i).map ((hull W).map g) := by
  let k := Glaze.Chg.pushVP (Glass.rat _) W ⋙ W.toReal
  have t : (VP.eval i).map (k.map f) = (VP.eval i).map (k.map g) :=
    congrArg (Raw.baseChange (Glass.ratReal C.R).map.f).map
      (congrArg (Raw.baseChange (Glass.rat C.R).map.f).map h)
  exact congrArg C.R.W.arch.evalEnd.map
    (reflect W.arch.trivialization.equiv (VP.eval i) t)

private lemma reveals {α : Type} {I : Type} {R : Realization} [R.World]
    {b : Budget α} {B : α → AxBlock ℝ I} (s : Sonde R b B)
    {X Y : Obj (House R b B)} (f g : X ⟶ Y) {P Q} (r : RepBy X P) (t : RepBy Y Q)
    (h : (Obj.change s.change).map f = (Obj.change s.change).map g) :
    s.change.map (r.send t f) = s.change.map (r.send t g) := by
  rw [← RepBy.change_send,← RepBy.change_send,h]

private theorem pm (hx : W.station.Slot ps x) :
    IsPMat W.rays ((sky W x).slot ps) :=
  ((WX.Tray.Solid.blank (x := W.shelf ps x) hx).push _).pmArch

variable {X Y : House C.R W.b W.B}

private abbrev Ear (x : W.α → Wrd W.I) (ps) :=
  RepAt ((base x).slot ps)

private abbrev sample (r : Ear x ps a X) :
    Sample ((sky W x).slot ps) a ((hull W).obj X) :=
  (r.viaTxn (W.window (.rat _) ps x)).viaPush W.toArch

private theorem sent (r : Ear x ps a X) (t : Ear y qs b Y) (l : a+d ≤ b)
    {f : Sat ((base x).slot ps) ((base y).slot qs) d}
    {g : Sat ((earth W x).slot ps) ((earth W y).slot qs) d}
    (h : (W.window (.rat _) ps x).Rel (W.window (.rat _) qs y) f g) :
    (sample r).send (sample t) ((g.push W.changeArch).Γ.app a b l) =
      (hull W).map (r.send t (f.Γ.app a b l)) :=
  (RepBy.viaPush_sat W.toArch _ _ _ l).trans (congrArg W.toArch.map
    (Txn.viaTxn_send _ _ r t (h.comm a b l)))

private def read (i : W.α) (r : Ear x ps a X) (t : Ear y qs b Y) (l : a+d ≤ b) :=
  AddMonoidHom.mk' (fun f : Sat ((base x).slot ps) ((base y).slot qs) d =>
    (W.arch.eval i).map ((hull W).map (r.send t (f.Γ.app a b l))))
    fun _ _ => by rw [Sat.Γ_add, Sat.add_app, RepBy.send_add, Functor.map_add, Functor.map_add]

private def hear (i : W.α) (r : Ear x ps a X) (t : Ear y qs b Y) (l : a+d ≤ b) :=
  AddMonoidHom.mk' (fun f : Sat ((sky W x).slot ps) ((sky W y).slot qs) d =>
    (sample r).shot (sample t) i (f.Γ.app a b l))
    fun _ _ => by rw [Sat.Γ_add, Sat.add_app, Sample.shot_add]

private theorem hear_tint (light : W.b.Light)
    (i : W.α) (r : Ear x ps a X) (t : Ear y qs b Y) (l : a+d ≤ b)
    (hy : W.station.Slot qs y)
    {f : Sat ((base x).slot ps) ((base y).slot qs) d}
    {g : Sat ((earth W x).slot ps) ((earth W y).slot qs) d}
    (h : (W.window (.rat _) ps x).Rel (W.window (.rat _) qs y) f g)
    (k : W.α → ℕ) (hk : Moderate W.b.u (fun i => (k i : ℝ))) :
    hear i r t l ((g.push W.changeArch).append (tint _ (fun i => k i))) =
      read i r t l (k i • f) := by
  rw [map_nsmul]
  change (sample r).shot _ _ _ = _
  rw [Sat.Γ_append, Sat.append_app, (sample r).shot_comp (sample t),
    ← Sample.see_coeHom, see_tint light (pm hy) hk, End.coeHom_smul,
    End.coeHom_one, Linear.comp_smul, Category.comp_id, Nat.cast_smul_eq_nsmul,
    Sample.shot, sent r t l h]
  rfl

private def Silent (f : Sat ((base x).slot ps) ((base y).slot qs) d) (s : W.Probe) : Prop :=
  ∀ a b l, (Obj.change s.change).map (f.Γ.app a b l) = 0

private theorem hush (i p) (r : Ear x ps a X) (t : Ear y qs b Y) (l : a+d ≤ b)
    (f : Sat ((base x).slot ps) ((base y).slot qs) d)
    (h : ∀ n, Silent f ⟨i,p,n⟩) :
    read i r t l f = 0 := by
  rw [← map_zero (read i r t l)]
  apply raw_sky
  apply jointly i p
  intro n
  exact reveals _ _ _ r t (by rw [Sat.Γ_zero, Sat.zero_app, Functor.map_zero]; exact h n _ _ _)

private theorem transfer (light : W.b.Light)
    (hx : W.station.Slot ps x) (hy : W.station.Slot qs y)
    (f : ι → Sat ((base x).slot ps) ((base y).slot qs) d)
    (g : ι → Sat ((earth W x).slot ps) ((earth W y).slot qs) d)
    (h : ∀ j, (W.window (.rat _) ps x).Rel (W.window (.rat _) qs y) (f j) (g j))
    (k : ι → W.α → ℕ) (hk : ∀ j, Moderate W.b.u (fun i => (k j i : ℝ)))
    (e : ∀ i, ∃ p, ∀ n, Silent (∑ j, k j i • f j) ⟨i,p,n⟩) :
    ∑ j, ((g j).push W.changeArch).append (tint _ (fun i => k j i)) = 0 := by
  refine Sat.ext_Γ_high (pm hx).toIsSheaf (pm hy).toIsSheaf ?_
  filter_upwards [hx.scan.pm.repr_high,
    (W.rays.high_shift d).eventually hy.scan.pm.repr_high] with a bx by'
  obtain ⟨X,⟨r⟩⟩ := RepBy.exists_repBy bx
  obtain ⟨Y,⟨t⟩⟩ := RepBy.exists_repBy by'
  refine (sample r).shot_ext (sample t) _ _ (fun i => ?_)
  obtain ⟨p,hp⟩ := e i
  change hear i r t le_rfl (∑ _, _) = hear i r t le_rfl 0
  rw [map_zero, map_sum, ← hush i p r t le_rfl _ hp, map_sum]
  exact Finset.sum_congr rfl fun j _ => hear_tint light i r t _ hy (h j) (k j) (hk j)

/-! ## Assembly vanishing from sensor tests -/

public abbrev tone (s : W.Probe) := (s.tw W.dial).lin
public abbrev cut (s : W.Probe) := (s.tw W.dial).cut

variable {P : Panel ι W.T}

omit [Fintype ι] in
public abbrev panel (P : Panel ι W.T) (s : W.Probe) : Panel ι (STw s.p W.I) :=
  ⟨cut s P.page, fun j => cut s (P.leaf j),
   fun j => OrderHomClass.mono _ (P.le j), cut s P.fee⟩

variable {f : ι → ∀ i, WOp (x i) (y i)}

public abbrev readout (h : ∀ j, W.station.Has [P.leaf j] d (f j)) (s : W.Probe) (j : ι) :
    Sat ((ping s x).slot [(panel P s).leaf j]) ((ping s y).slot [(panel P s).leaf j]) (tone s d) :=
  ((f j s.i).eval s.sense [(panel P s).leaf j]).relax (OrderHomClass.mono (STw.ofTT s.p) ((h j).cost s.i))

variable {k : Cut W.T}

private abbrev play (x y : W.α → Wrd W.I) (P : Panel ι W.T) (d : W.T)
    (f : ι → ∀ i, WOp (x i) (y i)) (j : ι) :
    Sat ((earth W x).slot [P.leaf j]) ((earth W y).slot [P.leaf j]) d :=
  W.evalG (.rat _) [P.leaf j] d (f j)

private theorem rel_play
    (A : P.Split (base y))
    (H : P.Split (earth W y))
    (d : W.T) (f : ι → ∀ i, WOp (x i) (y i)) (j : ι) :
    (W.window (.rat _) [P.page] x).Rel (W.window (.rat _) [P.page,k] y)
      (A.packet (X:=base x) k j (W.station.eval [P.leaf j] d (f j)))
      (H.packet k j (play x y P d f j)) :=
  rel_packet A H (X:=base x) (X':=earth W x) j (k:=k) (k':=k)
    (a:=W.window (.rat _) [P.page] x)
    (b:=W.window (.rat _) [P.leaf j] x)
    (h:=W.window (.rat _) [P.page] y)
    (t:=fun i => W.window (.rat _) [P.leaf i] y)
    (u:=W.window (.rat _) [P.page,k] y)
    (Txn.Fee.eq (TMap.id _) _)
    (glass_drop (P.read j))
    (fun i => glass_drop (P.read i)) (glass_drop .head)
    (f:=W.station.eval [P.leaf j] d (f j))
    (g:=play x y P d f j)
    (W.rel_evalG _ _ _ _)

private theorem silent_sum (s : W.Probe) {X Y : Sh W.I _ _}
    (a : Txn (Obj.change s.change) (s.tw W.dial) ((base x).slot ps) X)
    (b : Txn (Obj.change s.change) (s.tw W.dial) ((base y).slot qs) Y)
    (r : ι → ℕ) {d'}
    (f : ι → Sat ((base x).slot ps) ((base y).slot qs) d)
    (g : ι → Sat X Y d')
    (fee : Txn.Fee (s.tw W.dial) (s.tw W.dial) d d')
    (h : ∀ j, a.Rel b (f j) (g j)) (e : ∑ j, r j • g j = 0) :
    Silent (∑ j, r j • f j) s := by
  have z := Txn.Rel.sum fee Finset.univ fun j _ => (h j).nsmul (r j)
  rw [e] at z
  intro m n l
  rw [← cancel_mono (b.app n).hom, z.comm, Sat.Γ_zero, Sat.zero_app, comp_zero, zero_comp]

/-- Transaction with sensor slot names explicit. -/
private def echo (h : W.station.Slot ps x) (s : W.Probe) (rs)
    (e : rs = s.cuts W.dial ps) :
    Txn (Obj.change s.change) (s.tw W.dial)
      ((base x).slot ps) ((ping s x).slot rs) := by
  subst rs
  exact h.test s

private theorem echo_eval {g : ∀ i, WOp (x i) (y i)}
    (h : W.station.Has ps d g) (s : W.Probe) (rs) (e : rs = s.cuts W.dial ps) :
    (echo h.src s rs e).Rel (echo h.tgt s rs e)
      (W.station.eval ps d g)
      (((g s.i).eval s.sense rs).relax (e := tone s d)
        (OrderHomClass.mono (STw.ofTT s.p) (h.cost s.i))) := by
  subst rs
  exact (h.rel s).relax le_rfl
    (OrderHomClass.mono (STw.ofTT s.p) (h.cost s.i)) (Txn.Fee.eq _ _)

private theorem echo_drop (h : W.station.Slot ps x) (k : W.station.Slot qs x)
    (s : W.Probe) (rs ts) (u : rs = s.cuts W.dial ps) (v : ts = s.cuts W.dial qs)
    (e : Press ps qs) (e' : Press rs ts) :
    (echo h s rs u).NatRel (echo k s ts v)
      ((base x).drop e) ((ping s x).drop e') := by
  subst rs ts
  suffices r : W.station.Restr ps qs from h.natRel_res k r s
  intro t _
  apply Press.restrict
  intro p hp
  obtain ⟨p,hp0,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,hq,l⟩ := e _ hp0
  exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,OrderHomClass.mono _ l⟩

private theorem hush_packet
    (hx : W.station.Slot [P.page] x) (hy : W.station.Slot [P.page] y)
    (hk : W.station.Slot [P.page,k] y)
    (A : P.Split (base y))
    (h : ∀ j, W.station.Has [P.leaf j] d (f j))
    (s : W.Probe) (B : (panel P s).Split (ping s y)) (r : ι → ℕ)
    (e : B.Null (cut s k) r (readout h s)) :
    Silent (∑ j, r j • A.packet (X:=base x) k j (W.station.eval [P.leaf j] d (f j))) s := by
  refine silent_sum s
    (X:=(ping s x).slot [(panel P s).page])
    (Y:=(ping s y).slot [(panel P s).page,cut s k])
    (echo hx s [(panel P s).page] rfl) (echo hk s [(panel P s).page,cut s k] rfl) r
    (fun j => A.packet (X:=base x) k j (W.station.eval [P.leaf j] d (f j)))
    (fun j => B.packet (cut s k) j (readout h s j))
    ((Txn.Fee.eq _ _).comp (Txn.Fee.eq _ _)) (fun j => ?_) e
  refine rel_packet A B (X:=base x) (X':=ping s x) j (k:=k) (k':=cut s k)
    (a := echo hx s [(panel P s).page] rfl) (b := echo (h j).src s [(panel P s).leaf j] rfl)
    (h := echo hy s [(panel P s).page] rfl) (t := fun i => echo (h i).tgt s [(panel P s).leaf i] rfl)
    (u := echo hk s [(panel P s).page,cut s k] rfl) (Txn.Fee.eq _ _)
    (echo_drop hx (h j).src s [(panel P s).page] [(panel P s).leaf j] rfl rfl _ _)
    (fun i => echo_drop hy (h i).tgt s [(panel P s).page] [(panel P s).leaf i] rfl rfl _ _)
    (echo_drop hy hk s [(panel P s).page] [(panel P s).page,cut s k] rfl rfl _ _)
    (f:=W.station.eval [P.leaf j] d (f j)) (g:=readout h s j) ?_
  exact echo_eval (h j) s [(panel P s).leaf j] rfl

/-- The exact archimedean realization on one slot. -/
public abbrev sound (ps) (d) (g : ∀ i, WOp (x i) (y i)) :
    Sat ((sky W x).slot ps) ((sky W y).slot ps) d :=
  (W.evalG (.rat _) ps d g).push W.changeArch

/-- Weighted assembly of transport vanishes on restriction to a pin slot,
provided we can detect this on sensors (one sensor prime per index). -/
public theorem vanishing (light : W.b.Light)
    (hx : W.station.Slot [P.page] x) (hy : W.station.Slot [P.page] y)
    (hk : W.station.Slot [P.page,k] y)
    (A : P.Split (base y))
    (H : P.Split (earth W y))
    (h : ∀ j, W.station.Has [P.leaf j] d (f j))
    (u : ι → W.α → ℕ) (hu : ∀ j, Moderate W.b.u (fun i => (u j i : ℝ)))
    (e : ∀ i, ∃ p, ∀ n, let s : W.Probe := ⟨i,p,n⟩
      ∃ B : (panel P s).Split (ping s y), B.Null (cut s k) (fun j => u j i) (readout h s)) :
    ((H.push W.changeArch).assemble (fun j =>
      (sound [P.leaf j] d (f j)).append (tint _ (fun i => u j i)))).append
      ((sky W y).drop .head (qs:=[P.page,k])) = 0 := by
  refine (emit W.changeArch (X:=earth W x) H k (play x y P d f)
    (fun j => tint _ (fun i => u j i)) (fun j => tint _ (fun i => u j i))
    (fun j => tint_sat light (pm (h j).tgt) (pm hk) (hu j))).trans ?_
  refine transfer light hx hk
    (fun j => A.packet (X:=base x) k j (W.station.eval [P.leaf j] d (f j)))
    (fun j => H.packet k j (play x y P d f j))
    (rel_play A H d f) u hu ?_
  intro i
  obtain ⟨p,hp⟩ := e i
  refine ⟨p, fun n => ?_⟩
  obtain ⟨B,hB⟩ := hp n
  exact hush_packet hx hy hk A h _ B (fun j => u j i) hB

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Sonar
