module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleSite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Occupied
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SwitchZoom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.ToLaw

/-! ## Script -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

/-- Nominal script of a moving word. -/
structure Script (h : C.Covers G s) (u : I → ℝ) where
  w : I → Wrd ↥s
  ctrl : WrdCtrl u w

namespace Script

variable (x : h.Script u)

abbrev moving (p : I × Cab k) : Wrd ↥s :=
  (x.w p.1).shift p.2.val.logLen

lemma valid : (h.wx u).Valid x.moving :=
  C.model.valid (Budget.light_basic _) (h.wx u).allows
    (((x.ctrl.comp Prod.fst).mono (Scale.cab u k).lin).shift_cutoff (Scale.cab u k).lin_logLen)

lemma still : Still x.moving := .shift x.w

def pull (r : J → I) : h.Script (u ∘ r) where
  w := x.w ∘ r
  ctrl := x.ctrl.comp r

lemma exists_script {w} (hw : (h.wx u).Valid w) (hs : Still w) :
    ∃ x : h.Script u, w = x.moving := by
  have := h.nonempty
  let f (i : I) := (i, Cab.full k)
  exact ⟨⟨w ∘ f, (hw.ctrl.comp f).mono ((Scale.proper_cab u k).comp f)⟩,
    funext fun p => hs.full p.1 p.2⟩

abbrev page :=
  (h.tm u).functor ⋙ (h.wx u).station.X x.moving

def fee (a : ↥s) : Ctrl u ℝ :=
  ⟨fun i => (x.w i).margin C.model.cost a, x.ctrl.margin C.model.cost (fun _ => a)⟩

lemma fee_scaling :
    (Scale.cab u k).geo.scale ∘ x.fee = (h.wx u).margins x.valid 0 := by
  ext a p
  simp [WX.margins,moving,WW.margin_shift]
  rfl

lemma frame : IsFrame x.fee x.fee FrameRule (RΓ x.page) := by
  let S := Scale.cab u k
  have a := (h.wx u).frameG (.clear _) x.valid 0
  have b := a.translate_null (S.null_shift C.R s)
  rw [S.width_shift,add_zero,sub_zero] at b
  exact b.precomp S.geo S.geo_apart (S.geo.preservesFrameRule S.site) x.fee_scaling x.fee_scaling

lemma pm : IsPMat (nominalRays u s) x.page :=
  (h.aligned u).pMat ((h.wx u).isPMatG _ x.valid)

structure Roomy (d : NT u s) : Prop where
  null : d.Null
  pays : x.fee ≤ d.width

lemma cofinal (d : NT u s) : ∃ e, d ≤ e ∧ x.Roomy e := by
  obtain ⟨e,l,n,b⟩ := d.exists_null_ge_wideWith x.fee
  exact ⟨e,l,n,n.wideWith_iff.mp b⟩

variable {x} {d e : NT u s}

lemma Roomy.pull (p : x.Roomy d) (r : J → I) :
    (x.pull r).Roomy (d.reindex r (.refl _)) :=
  ⟨p.null.reindex r _, fun a => by rw [Twist.width_reindex]; exact fun _ => p.pays a _⟩

lemma Roomy.token (p : x.Roomy d) : h.Token u x.moving [] d :=
  .model x.valid x.still
    (x.frame.toInertia.concentrated (p.null.wideWith_iff.mpr p.pays))

open scoped SharedCat.Cut in
lemma inc_split
    (a : h.Token u x.moving [] d) (b : h.Token u x.moving [] e) (l : d ≤ e) :
    IsSplitMono (a.inc b l) :=
  (a.rep.rel_send b.rep _).mono.mp (x.frame.mono_Γ x.pm.toIsSheaf (homOfLE l))

lemma shrink (M : Memo h)
    (a : h.Token u x.moving [] d) (b : h.Token u x.moving [] e) (l : d ≤ e) :
    M.Done b → M.Done a :=
  M.back (.inc a b l) (inc_split a b l)

lemma via_room (M : Memo h) (a : h.Token u x.moving [] d)
    (test : ∀ e (b : x.Roomy e), M.Done b.token) :
    M.Done a := by
  obtain ⟨e,l,b⟩ := x.cofinal d
  exact shrink M a b.token l (test e b)

end Script

end BSD.P4.Context.Covers
end

/-! ## Admission -/

@[expose] public noncomputable section
set_option maxHeartbeats 100000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev reel (h : C.Covers G s) (u : I → ℝ) (r : J → I) :=
  (h.step r (.refl (u ∘ r))).pullG (.clear _)

namespace Token

variable {w n m} (x : h.Token u w [] n) (y : h.Token u w [] m)
variable (r : J → I)

abbrev cmpOnly : (h.reel u r).obj x.obj ≅ (x.pullOnly r).obj :=
  x.cmp r _

lemma cmp_nat (l : n ≤ m) :
    (h.reel u r).map (x.inc y l) ≫ (y.cmpOnly r).hom =
      (x.cmpOnly r).hom ≫ (x.pullOnly r).inc (y.pullOnly r)
        ((reindexNT s r (.refl _)).monotone l) :=
  ((h.step r (.refl (u ∘ r))).txnToG (.clear _) x.valid (h.step_word ..)).repIsoTo_nat
    (h.step_tm ..) (h.step_tm ..) ((h.tm u).monotone l)
    ((h.tm _).monotone ((reindexNT s r (.refl _)).monotone l))
    x.rep (x.pullOnly r).rep y.rep (y.pullOnly r).rep

lemma cmp_trans {K : Type} (q : K → J) :
    (h.reel (u ∘ r) q).map (x.cmpOnly r).hom ≫ ((x.pullOnly r).cmpOnly q).hom =
      (x.cmpOnly (r ∘ q)).hom := by
  let s₁ := h.step r (.refl (u ∘ r))
  let s₂ := h.step q (.refl ((u ∘ r) ∘ q))
  let s₃ := h.step (r ∘ q) (.refl (u ∘ (r ∘ q)))
  have em := s₁.same_txnToG_trans (.clear _) s₂ x.valid (x.pullOnly r).valid
    (h.step_word ..) (h.step_word ..)
  exact Txn.repIsoTo_trans
    (s₁.txnToG (.clear _) x.valid (h.step_word ..))
    (s₂.txnToG (.clear _) (x.pullOnly r).valid (h.step_word ..))
    (τ := s₁.tm) (σ := s₂.tm) (ρ := s₃.tm)
    (s₃.txnToG (.clear _) x.valid (h.step_word ..)) em
    (h.step_tm ..) (h.step_tm ..) (h.step_tm ..)
    x.rep (x.pullOnly r).rep ((x.pullOnly r).pullOnly q).rep

lemma inc_comp {d e} (y : h.Token u w [] d) (z : h.Token u w [] e)
    (l : d ≤ e) (m : e ≤ n) :
    y.inc z l ≫ z.inc x m = y.inc x (l.trans m) := by
  unfold inc
  erw [← RepBy.send_comp, ← Functor.map_comp]
  rfl

end Token

open Limits

section

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma square_split {A : Type*} [Category* A] [Abelian A] {a b c d : A}
    {i : a ⟶ b} {j : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d}
    (h : IsPushout i j f g) (hd : Projective d) :
    ∃ (u : d ⟶ b) (v : d ⟶ c), u ≫ f + v ≫ g = 𝟙 _ := by
  have : Epi (biprod.desc f g) := by
    refine ⟨fun p q e => h.hom_ext ?_ ?_⟩
    · simpa using (biprod.inl ≫= e)
    · simpa using (biprod.inr ≫= e)
  let s := Projective.factorThru (𝟙 d) (biprod.desc f g)
  refine ⟨s ≫ biprod.fst,s ≫ biprod.snd, ?_⟩
  have t := congrArg (fun w : b ⊞ c ⟶ b ⊞ c => s ≫ w ≫ biprod.desc f g) biprod.total
  simpa [-biprod.total, Preadditive.add_comp,Preadditive.comp_add,s] using t

end

section

variable {P : Type*} [Category* P] [Preadditive P] {A B C' D : Obj P}
variable {i : A ⟶ B} {j : A ⟶ C'} {f : B ⟶ D} {g : C' ⟶ D}
variable {a b c d : P}
variable (p : RepBy A a) (q : RepBy B b) (r : RepBy C' c) (s' : RepBy D d)

private lemma lift_split (h : IsPushout i j f g) :
    ∃ (u : d ⟶ b) (v : d ⟶ c), u ≫ q.send s' f + v ≫ r.send s' g = 𝟙 _ := by
  obtain ⟨u,v,e⟩ := square_split h (Projective.of_iso s'.iso.symm inferInstance)
  exact ⟨s'.send q u,s'.send r v,by
    rw [← RepBy.send_comp,← RepBy.send_comp,← RepBy.send_add,e,RepBy.send_id]⟩

end

namespace Script

/-- Four roomy corners for two complementary cuts. -/
structure Square (x : h.Script u) (a b c d : NT u s) : Prop where
  ra : x.Roomy a
  rb : x.Roomy b
  rc : x.Roomy c
  rd : x.Roomy d
  ab : a ≤ b
  ac : a ≤ c
  bd : b ≤ d
  cd : c ≤ d
  rays : ∃ i p q,
    a + ((nominalRays u s).rayCut i false p).val = b ∧
    a + ((nominalRays u s).rayCut i true q).val = c ∧
    b + ((nominalRays u s).rayCut i true q).val = d

namespace Square

variable {x : h.Script u} {a b c d} (p : x.Square a b c d)

private lemma push :
    IsPushout ((Γ x.page).map (homOfLE p.ab)) ((Γ x.page).map (homOfLE p.ac))
      ((Γ x.page).map (homOfLE p.bd)) ((Γ x.page).map (homOfLE p.cd)) := by
  obtain ⟨i,r,s,ab,ac,bd⟩ := p.rays
  let e := ΓzeroIso x.page
  have : ((RΓ x.page).obj a).IsLE 0 := p.ra.token.conc.2
  exact (SlotAcyclic.isPushout_H0 ab ac bd (homOfLE p.ab) (homOfLE p.ac)
      (homOfLE p.bd) (homOfLE p.cd) (x.pm.toIsWeak.recovers i r s)
      (CochainComplex.isZero_of_isLE _ 0 _)).of_iso
    (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

private abbrev pageRep {e} (t : x.Roomy e) : RepAt x.page e t.token.obj :=
  t.token.rep

lemma admits :
    ∃ (f : p.rd.token.obj ⟶ p.rb.token.obj) (g : p.rd.token.obj ⟶ p.rc.token.obj),
      f ≫ p.rb.token.inc p.rd.token p.bd + g ≫ p.rc.token.inc p.rd.token p.cd = 𝟙 _ :=
  lift_split (pageRep p.rb) (pageRep p.rc) (pageRep p.rd) p.push

end Square
end Script

abbrev reNT {I J : Type} {u : I → ℝ} {s} (r : J → I) :=
  reindexNT s r (.refl (u ∘ r))

namespace Token

variable {w d} (x : h.Token u w [] d)
variable (r : J → I) {e} (y : h.Token (u ∘ r) (w ∘ row r) [] e)
variable (l : e ≤ reNT r d)

/-- Narrower token, on bigger index set. -/
def stream : y.obj ⟶ (h.reel u r).obj x.obj :=
  y.inc (x.pullOnly r) l ≫ (x.cmpOnly r).inv

lemma inc_stream {f} (t : h.Token (u ∘ r) (w ∘ row r) [] f) (a : f ≤ e) :
    t.inc y a ≫ x.stream r y l = x.stream r t (a.trans l) := by
  unfold stream
  rw [← Category.assoc]
  exact inc_comp (x.pullOnly r) t y a l =≫ _

lemma inc_refl : x.inc x le_rfl = 𝟙 _ := by
  unfold inc
  exact (congrArg (x.rep.send x.rep) ((Γ _).map_id _)).trans (RepBy.send_id _)

lemma stream_iso (b : e = reNT r d) : IsIso (x.stream r y l) := by
  subst e
  change IsIso ((x.pullOnly r).inc (x.pullOnly r) le_rfl ≫ (x.cmpOnly r).inv)
  rw [inc_refl,Category.id_comp]
  exact inferInstanceAs (IsIso (x.cmpOnly r).inv)

private lemma conjugate {P : Type*} [Category* P] {A B C D E : P}
    (f : A ⟶ B) (g : C ⟶ D) (a : A ≅ C) (b : B ≅ D) (c : E ≅ B) (d : E ≅ D)
    (nat : f ≫ b.hom = a.hom ≫ g) (tr : c.hom ≫ b.hom = d.hom) :
    f ≫ c.inv = a.hom ≫ g ≫ d.inv := by
  have : c ≪≫ b = d := Iso.ext tr
  rw [← this,← Category.assoc,← nat]
  simp

lemma pull_stream {K : Type} (q : K → J) :
    (h.reel (u ∘ r) q).map (x.stream r y l) =
      (y.cmpOnly q).hom ≫ x.stream (r ∘ q) (y.pullOnly q) ((reNT q).monotone l) := by
  let z := x.pullOnly r
  unfold stream
  rw [Functor.map_comp]
  exact conjugate _ _ (y.cmpOnly q) (z.cmpOnly q)
    ((h.reel (u ∘ r) q).mapIso (x.cmpOnly r)) (x.cmpOnly (r ∘ q))
    (y.cmp_nat z q l) (x.cmp_trans r q)

end Token

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
