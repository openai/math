module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Deal


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5
open P4 P4.Wide Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {R : Type*} [Ring R] [Price (Raw R)]

structure BandBuy (u : I → ℝ) (X : I → Band (Raw R)) : Prop where
  size {a b} (ha : ExpLin u a) (hb : ExpLin u b) :
    ExpLin u (fun i => Fintype.card ((X i).B (a i) (b i)).shape)
  tr {a b c d} (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (hd : ExpLin u d)
      (h : c ≤ a) (k : d ≤ b) :
    Deal .lin u (fun i => (X i).tr (h i) (k i))
  split {a b c} (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (h : a ≤ b) (k : b ≤ c) :
    ∃ f : ∀ i, Splitting ((X i).tr (h i) le_rfl) ((X i).tr le_rfl (k i)),
      Deal .lin u (fun i => (f i).r) ∧
      Deal .lin u (fun i => (f i).s)

structure QuickBand (u : I → ℝ) (X : I → Band (Raw R)) : Prop extends BandBuy u X where
  buy {J : Type} (r : J → I) : BandBuy (u ∘ r) (fun i => X (r i))

lemma Deal.exists_cases
    {C : Type*} [Category* C] [Preadditive C] [Price C]
    {X Y : I → C} {r : Rate} {u : I → ℝ}
    {P : ∀ i, (X i ⟶ Y i) → Prop} (p : I → Prop)
    (h : ∃ f : ∀ i : {i // p i}, X i ⟶ Y i, Deal r (u ∘ Subtype.val) f ∧ ∀ i, P (Subtype.val i) (f i))
    (k : ∃ f : ∀ i : {i // ¬ p i}, X i ⟶ Y i, Deal r (u ∘ Subtype.val) f ∧ ∀ i, P (Subtype.val i) (f i)) :
    ∃ f, Deal r u f ∧ ∀ i, P i (f i) := by
  classical
  obtain ⟨f,h,Pf⟩ := h
  obtain ⟨g,k,Pg⟩ := k
  refine ⟨fun i => if w : p i then f ⟨i,w⟩ else g ⟨i,w⟩, .cases p ?_ ?_, ?_⟩
  · exact h.congr (fun i => by rw [_root_.dite_eq_left i.property])
  · exact k.congr (fun i => by rw [_root_.dite_eq_right i.property])
  · intro i
    dsimp
    split
    · exact Pf ⟨_,_⟩
    · exact Pg ⟨_,_⟩

namespace QuickBand
variable {u : I → ℝ} {X Y : I → Band (Raw R)} {J : Type}

lemma of_buy (h : ∀ {J : Type} (r : J → I), BandBuy (u ∘ r) (fun i => X (r i))) :
    QuickBand u X :=
  ⟨h id,h⟩

lemma reindex (hx : QuickBand u X) (r : J → I) :
    QuickBand (u ∘ r) (fun i => X (r i)) :=
  of_buy fun t => hx.buy (r ∘ t)

lemma congr (hx : QuickBand u X) (e : ∀ i, X i = Y i) :
    QuickBand u Y := funext e ▸ hx

variable {a b c : I → ℝ}

/-- Split inclusion of the later interval. -/
lemma left (hx : QuickBand u X)
    (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (h : a ≤ b) :
    ∃ f : ∀ i, (X i).B (a i) (c i) ⟶ (X i).B (b i) (c i),
      Deal .lin u f ∧ ∀ i, (X i).tr (h i) le_rfl ≫ f i = 𝟙 _ := by
  refine Deal.exists_cases (P:=fun i z => (X i).tr (h i) (le_refl (c i)) ≫ z = 𝟙 _) (fun i => b i ≤ c i) ?_ ?_
  · obtain ⟨g,p,_⟩ := (hx.buy _).split (ha.comp _) (hb.comp _) (hc.comp _)
      (fun i => h _) (fun i : {i // b i ≤ c i} => i.property)
    exact ⟨_,p,fun i => (g i).i_r⟩
  · exact ⟨_,.zero,fun i => ((X i).empty (le_of_not_ge i.property)).eq_of_src ..⟩

/-- Split projection to the earlier interval. -/
lemma right (hx : QuickBand u X)
    (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (h : b ≤ c) :
    ∃ f : ∀ i, (X i).B (a i) (b i) ⟶ (X i).B (a i) (c i),
      Deal .lin u f ∧ ∀ i, f i ≫ (X i).tr le_rfl (h i) = 𝟙 _ := by
  refine Deal.exists_cases (P:=fun i z => z ≫ (X i).tr (le_refl (a i)) (h i) = 𝟙 _) (fun i => a i ≤ b i) ?_ ?_
  · obtain ⟨g,_,p⟩ := (hx.buy _).split (ha.comp _) (hb.comp _) (hc.comp _)
      (fun i : {i // a i ≤ b i} => i.property) (fun i => h _)
    exact ⟨_,p,fun i => (g i).s_p⟩
  · exact ⟨_,.zero,fun i => ((X i).empty (le_of_not_ge i.property)).eq_of_src ..⟩

end QuickBand
end BSD.P5

namespace BSD.P5
open P4 P4.Wide Band.Hom Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {R : Type*} [Ring R] [Price (Raw R)]
variable {X Y Z : I → Band (Raw R)}

/-- Deal-price bounds on all affordable endpoints of a band map,
including affordable cofinality of allowances. -/
structure PaidBand (r : Rate) (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  src : QuickBand u X
  tgt : QuickBand u Y
  low {a} (ha : ExpLin u a) : ∃ b, ExpLin u b ∧ ∀ i, (f i).Allows (a i) (b i)
  high {b} (hb : ExpLin u b) : ∃ a, ExpLin u a ∧ ∀ i, (f i).Allows (a i) (b i)
  app {a b c d} (ha : ExpLin u a) (hb : ExpLin u b) (hc : ExpLin u c) (hd : ExpLin u d)
    (p : ∀ i, (f i).Allows (a i) (c i)) (q : ∀ i, (f i).Allows (b i) (d i)) :
    Deal r u (fun i => (f i).app (p i) (q i))

namespace PaidBand

variable {u : I → ℝ} {r : Rate} {f g : ∀ i, X i ⟶ Y i}

lemma congr (hf : PaidBand r u f) (e : ∀ i, f i = g i) : PaidBand r u g := funext e ▸ hf

lemma of_lin (hf : PaidBand .lin u f) : PaidBand r u f :=
  ⟨hf.src,hf.tgt,hf.low,hf.high,fun ha hb hc hd p q => (hf.app ha hb hc hd p q).of_lin⟩

/-- To estimate a map it suffices to probe at arbitrary first input and
last output endpoint, choosing other two endpoints freely. As in
the tame band-map test (`Wide.Band.MapTest`). -/
lemma probe (hx : QuickBand u X) (hy : QuickBand u Y)
    (h : ∀ {a d}, ExpLin u a → ExpLin u d →
      ∃ b c, ExpLin u b ∧ ExpLin u c ∧
      ∃ (p : ∀ i, (f i).Allows (a i) (c i)) (q : ∀ i, (f i).Allows (b i) (d i)),
        Deal r u (fun i => (f i).app (p i) (q i))) :
    PaidBand r u f where
  src := hx
  tgt := hy
  low ha := let ⟨_,_,_,hc,p,_⟩ := h ha ha; ⟨_,hc,p⟩
  high hd := let ⟨_,_,hb,_,_,q,_⟩ := h hd hd; ⟨_,hb,q⟩
  app {a b c d} ha hb hc hd p q := by
    obtain ⟨b',c',hb',hc',p',q',t⟩ := h ha hd
    obtain ⟨l,hl,el⟩ := hx.right ha hb (hb.max hb') le_sup_left
    obtain ⟨m,hm,em⟩ := hy.left (hc.min hc') hc hd inf_le_left
    have H := (hx.tr ha (hb.max hb') ha hb' le_rfl le_sup_right).of_lin.comp t
    have G := (hy.tr hc' hd (hc.min hc') hd inf_le_right le_rfl).comp hm
    refine (hl.of_lin.comp (H.comp G.of_lin)).congr fun i => ?_
    have e := (X i).tr (le_refl (a i)) (le_sup_left (a:=b i) (b:=b' i)) ≫=
      (f i).app_tr (p i) (q i) (inf_le_left (b:=c' i)) le_rfl
    simp only [tr_app] at e
    rw [← Category.assoc _ ((Y i).tr ..), tr_app, app_tr, ←e]
    simp only [Category.assoc,em,Category.comp_id]
    rw [←Category.assoc,el,Category.id_comp]

lemma strict (hx : QuickBand u X) (hy : QuickBand u Y)
    (fit : ∀ i, (f i).Fits 1)
    (h : ∀ {a b}, ExpLin u a → ExpLin u b →
        Deal r u (fun i => (f i).app ((fit i).refl (a i)) ((fit i).refl (b i)))) :
    PaidBand r u f :=
  probe hx hy (fun ha hb => ⟨_,_,hb,ha,_,_,h ha hb⟩)

lemma id (hx : QuickBand u X) :
    PaidBand r u (fun i => 𝟙 (X i)) :=
  strict hx hx (fun _ => Fits.id _) (fun _ _ =>
    (Deal.id _).congr (fun _ => (app_id_self ..).symm))

lemma zero (hx : QuickBand u X) (hy : QuickBand u Y) :
    PaidBand r u (fun i => (0 : X i ⟶ Y i)) :=
  strict hx hy (fun _ => Fits.zero _ _ _) (fun _ _ =>
    Deal.zero.congr (fun _ => (app_zero ..).symm))

lemma comp {g : ∀ i, Y i ⟶ Z i} (hf : PaidBand r u f) (hg : PaidBand r u g) :
    PaidBand r u (fun i => f i ≫ g i) := by
  refine probe hf.src hg.tgt fun ha hd => ?_
  obtain ⟨x,hx,p⟩ := hf.low ha
  obtain ⟨c,hc,p'⟩ := hg.low hx
  obtain ⟨y,hy,q'⟩ := hg.high hd
  obtain ⟨b,hb,q⟩ := hf.high hy
  exact ⟨_,_,hb,hc,fun i => (p i).comp (p' i), fun i => (q i).comp (q' i),
    ((hf.app ha hb hx hy p q).comp (hg.app hx hy hc hd p' q')).congr fun _ => app_app ..⟩

lemma neg (hf : PaidBand r u f) : PaidBand r u (fun i => -f i) := by
  refine probe hf.src hf.tgt (fun ha hd => ?_)
  obtain ⟨_,hc,p⟩ := hf.low ha
  obtain ⟨_,hb,q⟩ := hf.high hd
  exact ⟨_,_,hb,hc,fun i => (p i).neg, fun i => (q i).neg,
    (hf.app ha hb hc hd p q).neg.congr fun i => (app_neg (p i) (q i)).symm⟩

lemma add (hf : PaidBand r u f) (hg : PaidBand r u g) :
    PaidBand r u (fun i => f i + g i) := by
  refine probe hf.src hf.tgt (fun ha hd => ?_)
  obtain ⟨_,hc,p⟩ := hf.low ha
  obtain ⟨_,hb,q⟩ := hf.high hd
  obtain ⟨_,hc',p'⟩ := hg.low ha
  obtain ⟨_,hb',q'⟩ := hg.high hd
  have x := hf.app ha (hb.max hb') (hc.min hc') hd
    (fun i => (p i).mono le_rfl inf_le_left) (fun i => (q i).mono le_sup_left le_rfl)
  have y := hg.app ha (hb.max hb') (hc.min hc') hd
    (fun i => (p' i).mono le_rfl inf_le_right) (fun i => (q' i).mono le_sup_right le_rfl)
  refine ⟨_,_,hb.max hb',hc.min hc',
    fun i => ((p i).mono le_rfl inf_le_left).add ((p' i).mono le_rfl inf_le_right),
    fun i => ((q i).mono le_sup_left le_rfl).add ((q' i).mono le_sup_right le_rfl),
    (x.add y).congr fun i => ?_⟩
  symm
  exact app_add ..

lemma sub (hf : PaidBand r u f) (hg : PaidBand r u g) :
    PaidBand r u (fun i => f i - g i) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma zact {C : Type*} [Category* C] [Preadditive C] {X Y : Band C}
    {f : X ⟶ Y} {a b c d : ℝ} (p : f.Allows a c) (q : f.Allows b d) (n : ℤ) :
    ∃ h k, n • f.app p q = (n • f).app h k := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    obtain ⟨h,k,e⟩ := ih
    simp only [add_smul, one_smul, e]
    exact ⟨h.add p, k.add q, (app_add h k p q).symm⟩
  | pred n ih =>
    obtain ⟨h,k,e⟩ := ih
    simp only [sub_smul, one_smul, e]
    exact ⟨h.sub p,k.sub q,(app_sub h k p q).symm⟩

lemma zsmul (hf : PaidBand r u f) {n : I → ℤ} (hn : ExpLin u (fun i => n i)) :
    PaidBand r u (fun i => n i • f i) := by
  refine probe hf.src hf.tgt fun ha hd => ?_
  obtain ⟨_,hc,p⟩ := hf.low ha
  obtain ⟨_,hb,q⟩ := hf.high hd
  choose h k e using fun i => zact (p i) (q i) (n i)
  exact ⟨_,_,hb,hc,h,k,((hf.app ha hb hc hd p q).zsmul hn).congr e⟩

variable {J : Type}

private lemma envelope (e : J → I) {a : J → ℝ} (ha : ExpLin (u ∘ e) a) :
    ∃ b, ExpLin u b ∧ ∀ j, |a j| ≤ b (e j) :=
  let ⟨_,_,h⟩ := ha.bound
  ⟨_,((lin_pace _).const_mul _).exp,h⟩

lemma reindex (hf : PaidBand r u f) (e : J → I) :
    PaidBand r (u ∘ e) (fun i => f (e i)) := by
  have x := hf.src.reindex e
  have y := hf.tgt.reindex e
  refine probe x y fun ha hd => ?_
  obtain ⟨_,ha',ma⟩ := envelope e ha
  obtain ⟨_,hd',md⟩ := envelope e hd
  obtain ⟨_,hc,p⟩ := hf.low ha'.neg
  obtain ⟨_,hb,q⟩ := hf.high hd'
  have A := x.tr ha (hb.comp e) (ha'.neg.comp e) (hb.comp e)
    (fun j => (abs_le.mp (ma j)).1) le_rfl
  have D := y.tr (hc.comp e) (hd'.comp e) (hc.comp e) hd le_rfl
    (fun j => (abs_le.mp (md j)).2)
  have M := (hf.app ha'.neg hb hc hd' p q).reindex e
  exact ⟨_,_,hb.comp e,hc.comp e,
    fun j => (p _).mono (abs_le.mp (ma j)).1 le_rfl, fun j => (q _).mono le_rfl (abs_le.mp (md j)).2,
    (A.of_lin.comp (M.comp D.of_lin)).congr fun _ => by rw [app_tr,tr_app]⟩

private lemma spliced (p : I → Prop) {P : I → ℝ → Prop}
    (h : ∃ a, ExpLin (fun i : {i // p i} => u i) a ∧ ∀ i : {i // p i}, P i (a i))
    (k : ∃ b, ExpLin (fun i : {i // ¬p i} => u i) b ∧ ∀ i : {i // ¬p i}, P i (b i)) :
    ∃ a, ExpLin u a ∧ ∀ i, P i (a i) := by
  classical
  obtain ⟨a,ha,g⟩ := h
  obtain ⟨b,hb,f⟩ := k
  obtain ⟨_,ha',a'⟩ := envelope Subtype.val ha
  obtain ⟨_,hb',b'⟩ := envelope Subtype.val hb
  refine ⟨fun i => if h : p i then a ⟨i,h⟩ else b ⟨i,h⟩,
    (ha'.max hb').of_le' (fun i => ?_), fun i => ?_⟩
  · split
    · exact le_max_of_le_left (a' _)
    · exact le_max_of_le_right (b' _)
  · dsimp
    split
    · exact g ⟨_,_⟩
    · exact f ⟨_,_⟩

lemma cases (hx : QuickBand u X) (hy : QuickBand u Y) (p : I → Prop)
    (h : PaidBand r (u ∘ Subtype.val) (fun i : {i // p i} => f i))
    (k : PaidBand r (u ∘ Subtype.val) (fun i : {i // ¬p i} => f i)) :
    PaidBand r u f where
  src := hx
  tgt := hy
  low {a} ha := spliced p (P:=fun i b => (f i).Allows (a i) b) (h.low (ha.comp _)) (k.low (ha.comp _))
  high {b} hb := spliced p (P:=fun i a => (f i).Allows a (b i)) (h.high (hb.comp _)) (k.high (hb.comp _))
  app ha hb hc hd _ _ :=
    .cases p (h.app (ha.comp _) (hb.comp _) (hc.comp _) (hd.comp _) _ _)
      (k.app (ha.comp _) (hb.comp _) (hc.comp _) (hd.comp _) _ _)

end PaidBand
end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
