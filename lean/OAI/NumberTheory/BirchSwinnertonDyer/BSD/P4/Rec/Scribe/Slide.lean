module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES

/-!
# Passing to the compressed trine

Given compression of source, target, edge and homotopy, compatible with
coefficient maps, follow an extension marking through to the compressed
trine.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open Preadditive Category

variable {C : Type*} [Category* C] [Abelian C]
variable {T W F E D L V : Trine (CochainComplex C ℤ)}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Commuting comparison of coefficients and compression. -/
structure Square (c : Cut W T) (d : Cut F E) (a : W.Hom F) (b : T.Hom E) : Prop where
  X : c.X ≫ b.X = a.X ≫ d.X
  B : c.B ≫ b.B = a.B ≫ d.B
  N : c.N ≫ b.N = a.N ≫ d.N
  R : c.R ≫ b.R = a.R ≫ d.R
  homotopy i j : c.h.hom i j ≫ b.R.f j = a.X.f i ≫ d.h.hom i j

namespace Cut

open mappingCone

variable (c : Cut W T)

@[reassoc]
lemma inl_cone (n : ℤ) :
    inlX W.f n ≫ c.cone.f n =
      c.X.f _ ≫ inlX T.f n +
        c.h.hom (n+1) n ≫ T.ιR.f n ≫ (inr T.f).f n := by
  simp [inlX, cone, mapOfHomotopy]
  change c.homotopy.hom _ _ ≫ _ = _
  simp [homotopy]

lemma inr_cone : inr W.f ≫ c.cone = c.locals ≫ inr T.f :=
  triangleMapOfHomotopy_comm₂ _

@[reassoc] lemma inr_f_cone (n : ℤ) :
    (inr W.f).f n ≫ c.cone.f n = c.locals.f n ≫ (inr T.f).f n :=
  congrArg (·.f n) c.inr_cone

variable {A : C}

/-- Projected closed negative lift. -/
@[instance_reducible]
def leaf (ℓ : W.Leaf A) : T.Leaf A where
  lB := ℓ.lB ≫ c.B.f 1
  γ := ℓ.γ ≫ c.N.f 1
  dl := by rw [assoc, c.B.comm, reassoc_of% ℓ.dl, zero_comp]
  dγ := by rw [assoc, c.N.comm, reassoc_of% ℓ.dγ, zero_comp]

/-- No homotopy correction on leaf (zero global column). -/
lemma leaf_cycle (ℓ : W.Leaf A) :
    ℓ.cycle ≫ c.cone.f 1 = (c.leaf ℓ).cycle := by
  have hB := congrArg (·.f 1) c.inB
  simp only [comp_f] at hB
  have hN := congrArg (·.f 1) c.inN
  simp only [comp_f] at hN
  simp [Trine.Leaf.cycle, Trine.wheel, liftX, c.inr_f_cone,
    reassoc_of% hB, reassoc_of% hN, leaf]

lemma leaf_map (ℓ : W.Leaf A) :
    ℓ.cl ≫ homologyMap c.cone 1 = (c.leaf ℓ).cl := by
  simp only [Trine.Leaf.cl, classOf_map, c.leaf_cycle]

@[reassoc]
lemma betti_residual (ℓ : W.Leaf A) (y : A ⟶ W.X.X 1) :
    (y ≫ W.i.f 1 - ℓ.lB) ≫ c.B.f 1 = (y ≫ c.X.f 1) ≫ T.i.f 1 - (c.leaf ℓ).lB := by
  rw [sub_comp, assoc, ← comp_f, c.betti, comp_f, assoc]
  rfl

@[reassoc]
lemma finite_residual (ℓ : W.Leaf A) (y : A ⟶ W.X.X 1) :
    (y ≫ W.j.f 1 - ℓ.γ) ≫ c.N.f 1 = (y ≫ c.X.f 1) ≫ T.j.f 1 - (c.leaf ℓ).γ := by
  rw [sub_comp, assoc, ← comp_f, c.localize, comp_f, assoc]
  rfl

lemma residue_zero (z : T.R.d 0 1 = 0) (y : A ⟶ W.X.X 1) (r : y ≫ W.k.f 1 = 0) :
    (y ≫ c.X.f 1) ≫ T.k.f 1 = 0 := by
  have h := c.h.comm 1
  rw [dNext_eq c.h.hom (i:=1) (i':=2) rfl, c.trim, comp_zero,
    prevD_eq c.h.hom (j:=1) (j':=0) rfl, z, comp_zero, zero_add, zero_add] at h
  rw [assoc, ← comp_f, ← h, comp_f, reassoc_of% r, zero_comp]

end Cut

namespace Square

open mappingCone
variable {c : Cut W T} {d : Cut F E} {a : W.Hom F} {b : T.Hom E} (s : Square c d a b)

include s

lemma loc : c.locals ≫ b.loc = a.loc ≫ d.locals := by
  apply E.ext <;> simp [Trine.Hom.loc, Cut.locals, Trine.πB, Trine.πN, Trine.πR, s.B, s.N, s.R]

lemma cone : c.cone ≫ b.map = a.map ≫ d.cone := by
  ext n
  simp only [comp_f, Trine.Hom.map]
  apply ext_fromX
  · rw [c.inl_cone_assoc, add_comp, assoc, inlX_map, assoc, assoc, inr_f_map, inlX_map_assoc,
      d.inl_cone, comp_add]
    rw [← assoc, ← comp_f, s.X, comp_f, assoc]
    rw [← assoc (T.ιR.f n), ← comp_f, b.ιR_loc, comp_f, assoc]
    rw [reassoc_of% s.homotopy]
  · rw [c.inr_f_cone_assoc, inr_f_map, inr_f_map_assoc, d.inr_f_cone,
      ← assoc, ← comp_f, s.loc, comp_f, assoc]

lemma above {A : C} {ℓ : W.Leaf A}
    (y : A ⟶ W.X.X 1) (h : ℓ.Above a (y ≫ a.X.f 1)) (z : IsZero (E.R.X 1)) :
    (c.leaf ℓ).Above b ((y ≫ c.X.f 1) ≫ b.X.f 1) := by
  rw [assoc, ← comp_f, s.X, comp_f, ← assoc]
  constructor
  · rw [assoc, d.X.comm, ← assoc, h.dw, zero_comp]
  · dsimp only [Cut.leaf]
    rw [assoc, ← comp_f, s.B, comp_f, ← assoc, h.i, assoc (_ ≫ _) (F.i.f 1),
      ← comp_f, d.betti, comp_f, assoc (_ ≫ _) (d.X.f 1)]
  · dsimp only [Cut.leaf]
    rw [assoc, ← comp_f, s.N, comp_f, ← assoc, h.j, assoc (_ ≫ _) (F.j.f 1),
      ← comp_f, d.localize, comp_f, assoc (_ ≫ _) (d.X.f 1)]
  · exact z.eq_of_tgt ..

end Square

/-- Identity on a trine. -/
abbrev ident (W : Trine (CochainComplex C ℤ)) : W.Hom W where
  X := 𝟙 _
  B := 𝟙 _
  N := 𝟙 _
  R := 𝟙 _
  wi := by simp
  wj := by simp
  wk := by simp

lemma ident_map : (ident W).map = 𝟙 _ := by
  have : (ident W).loc = 𝟙 _ := by
    apply W.ext <;> simp [Trine.Hom.loc, Trine.πB, Trine.πN, Trine.πR]
  simp only [Trine.Hom.map, this]
  exact mappingCone.map_id _

lemma sesBin {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : BinSum X X') (t : BinSum Y Y') (u : BinSum Z Z')
    (h : IsSES f g) (k : IsSES f' g') :
    IsSES (s.map t f f') (t.map u g g') := by
  let v := h.biprod_map k
  rw [← BinSum.std_map, ← BinSum.std_map] at v
  apply v.of_iso ((BinSum.std X X').iso s) ((BinSum.std Y Y').iso t) ((BinSum.std Z Z').iso u) <;>
    simp only [BinSum.iso, BinSum.mapIso, Iso.refl_hom, BinSum.map_map, id_comp, comp_id]

open mappingCone

@[instance_reducible]
private def parts (T : Trine (CochainComplex C ℤ)) (n : ℤ) :
    BinSum (T.X.X (n+1)) (T.Loc.X n) where
  pt := T.cone.X n
  fst := fstX T.f n
  snd := sndX T.f n
  inl := inlX T.f n
  inr := (inr T.f).f n
  inl_fst := inlX_fstX ..
  inl_snd := inlX_sndX ..
  inr_fst := inr_f_fstX ..
  inr_snd := inr_f_sndX ..
  total := fstX_inlX_add ..

private lemma parts_map (i : T.Hom E) (n : ℤ) :
    i.map.f n = (parts T n).map (parts E n) (i.X.f _) (i.loc.f n) := by
  apply (parts E n).hom_ext
  · rw [BinSum.map_fst]
    exact map_fstX ..
  · rw [BinSum.map_snd]
    exact map_sndX ..

variable {i : T.Hom E} {p : E.Hom L}

lemma sesCone (s : Trine.SES i p) : IsSES i.map p.map := by
  have l : IsSES i.loc p.loc := s.B.biprod_map (s.N.biprod_map s.R)
  refine .of_f fun n => ?_
  rw [parts_map, parts_map]
  exact sesBin _ _ _ (s.X.f _) (l.f n)

lemma monoMark (s : Trine.SES i p) (z : L.cone.ExactAt 0) :
    Mono (homologyMap i.map 1) :=
  ((sesCone s).shortExact.homology_exact₁ 0 1 rfl).mono_g (z.isZero_homology.eq_of_src ..)

variable {R : Stack C} {r : Reactor R} {P : Vertical r}

lemma Card.unitH (k : Card L P) (b : IsZero (P.B 0)) (z : IsZero (L.R.X 0)) :
    L.cone.ExactAt 0 := by
  have h : IsZero (P.slot.term 0) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply P.ext
    · exact b.eq_of_src ..
    · rw [← k.u_qR, z.eq_of_src (k.qR.f 0) 0, comp_zero, zero_comp, zero_comp]
  have : (target P).ExactAt 0 := ShortComplex.exact_of_isZero_X₂ _ h
  exact (quasiIsoAt_iff_exactAt' k.close 0 this).mp inferInstance

variable {A : C}

/-- Has a representative with only Betti local component, and that prescribed. -/
def Shows (T : Trine (CochainComplex C ℤ)) (b : A ⟶ T.B.X 1)
    (e : A ⟶ T.cone.homology 1) : Prop :=
  ∃ (τ : A ⟶ T.X.X 2), ∃ h, T.cone.classOf 1 (T.wheel 1 τ b 0 0) h = e

variable {c : Cut W T} {d : Cut F E} {e : Cut D L} {v : Cut W V}
  {a : W.Hom F} {g : F.Hom D} {t : T.Hom V}

lemma read_mark (s : Trine.SES i p) (iso : ∀ n, IsIso (i.R.f n))
    (k : Card L P) (low : IsZero (P.B 0))
    (ca : Square c d a i) (dg : Square d e g p)
    (ct : Square c v (ident W) t)
    (ℓ : F.Leaf A)
    (x : A ⟶ W.cone.homology 1)
    (neg : x ≫ homologyMap a.map 1 = ℓ.cl)
    (y : A ⟶ F.X.X 1)
    (above : ℓ.Above g (y ≫ g.X.f 1))
    (b : A ⟶ T.B.X 1)
    (betti : (y ≫ F.i.f 1 - ℓ.lB) ≫ d.B.f 1 = b ≫ i.B.f 1)
    (res : (y ≫ d.X.f 1) ≫ E.k.f 1 = 0)
    (finite : ∀ n, n ≫ i.N.f 1 = (y ≫ F.j.f 1 - ℓ.γ) ≫ d.N.f 1 →
      n ≫ t.N.f 1 = 0) :
    Shows V (b ≫ t.B.f 1) (x ≫ homologyMap v.cone 1) := by
  have z n := (s.R.f n).isIso_f_iff.mp (iso n)
  have mono := monoMark s (k.unitH low (z 0))
  obtain ⟨u⟩ := Trine.Leaf.exists_descent s (dg.above y above (z 1))
  have cls : x ≫ homologyMap c.cone 1 = u.cl s := by
    rw [← cancel_mono (homologyMap i.map 1), u.cl_map, assoc, ← homologyMap_comp, ca.cone,
      homologyMap_comp, ← assoc, neg, d.leaf_map]
  have bet : u.b = b := by
    have := (s.B.f 1).mono
    rw [← cancel_mono (i.B.f 1), u.lift_b, ← d.betti_residual, betti]
  have r0 : u.r = 0 := by
    rw [← cancel_mono (i.R.f 1), u.lift_r, res, zero_comp]
  have n0 : u.n ≫ t.N.f 1 = 0 := finite u.n (by rw [u.lift_n, d.finite_residual])
  have through := ct.cone
  rw [ident_map, id_comp] at through
  rw [← through, homologyMap_comp, ← assoc, cls, Trine.Leaf.Descent.cl, classOf_map]
  have computed : u.cycle ≫ t.map.f 1 = V.wheel 1 ((-u.x) ≫ t.X.f 2) (b ≫ t.B.f 1) 0 0 := by
    rw [Trine.Leaf.Descent.cycle, T.wheel_map, bet, r0, zero_comp, n0]
    rfl
  unfold Shows
  refine ⟨(-u.x) ≫ t.X.f 2, ?_⟩
  erw [← computed]
  exact ⟨_,rfl⟩

namespace Card

variable {G : Type*} [Category* G] [Preadditive G]
  {S : Stack G} {s : Reactor S} {Q : Vertical s}
  {J : G ⥤ C} [J.Additive]
  (k : Card T (Q.image J)) {K : G}

lemma writes (x : J.obj K ⟶ W.cone.homology 1) (b : J.obj K ⟶ T.B.X 1)
    (h : Shows T b (x ≫ homologyMap c.cone 1))
    (y : K ⟶ Q.B 1)
    (betti : b ≫ (k.b 1).hom = J.map y) :
    Writes J (y ≫ Q.qB 1) (x ≫ homologyMap (k.press c) 1) := by
  obtain ⟨τ,z,e⟩ := h
  have value : T.wheel 1 τ b 0 0 ≫ (k.close ≫ (tint Q J).hom).f 1 =
      J.map (y ≫ Q.qB 1) := by
    rw [comp_f, k.wheel_close_assoc, J.map_comp, Q.map_qB, ← betti]
    change _ ≫ _ ≫ _ ≫ 𝟙 _ = _
    rw [comp_id, assoc]
  rw [press, homologyMap_comp, ← assoc, ← e, classOf_map, Writes, ← value]
  exact ⟨_, rfl⟩

lemma head_image (n) :
    T.j.f n ≫ k.qN.f n =
      -(T.i.f n ≫ (k.b n).hom ≫ (Q.image J).qB n + T.k.f n ≫ k.qR.f n) :=
  congrArg (·.f n) k.head_factor.choose_spec

lemma raw_compact (x : J.obj K ⟶ T.X.X 2)
    (b : K ⟶ Q.B 2) (bet : x ≫ T.i.f 2 ≫ (k.b 2).hom = J.map b)
    (j : x ≫ T.j.f 2 = 0)
    (r : x ≫ T.k.f 2 = 0)
    (inj : ∀ Z, Function.Injective (J.map (X := K) (Y := Z))) :
    b ≫ (Q.seg 2).fst ≫ Q.inc Q.start 2 = b := by
  have low : b ≫ Q.qB 2 = 0 := by
    apply inj
    rw [J.map_zero, J.map_comp, Q.map_qB, ← bet, assoc, assoc]
    have sum := x ≫= k.head_image 2
    rw [reassoc_of% j, zero_comp, comp_neg, comp_add, reassoc_of% r, zero_comp, add_zero] at sum
    exact neg_eq_zero.mp sum.symm
  have port : b ≫ (Q.seg 2).snd = 0 := by
    rw [← Q.qB_fst, reassoc_of% low, zero_comp]
  rw [← Q.seg_inc]
  conv_rhs => rw [← comp_id b, ← (Q.seg 2).total, comp_add, reassoc_of% port, zero_comp, add_zero]

lemma leaf_compact
    (ℓ : T.Leaf (J.obj K))
    (y : J.obj K ⟶ T.X.X 1)
    (b : K ⟶ Q.B 1)
    (bet : (y ≫ T.i.f 1 - ℓ.lB) ≫ (k.b 1).hom = J.map b)
    (j : y ≫ T.j.f 1 - ℓ.γ = 0)
    (r : y ≫ T.k.f 1 = 0)
    (inj : ∀ Z, Function.Injective (J.map (X := K) (Y := Z))) :
    (b ≫ Q.dB 1) ≫ (Q.seg 2).fst ≫ Q.inc Q.start 2 = b ≫ Q.dB 1 := by
  refine k.raw_compact (y ≫ T.X.d 1 2) _ ?_ ?_ ?_ inj
  · erw [J.map_comp, ← bet]
    have db : J.map (Q.dB 1) = (Q.image J).dB 1 := rfl
    erw [assoc _ (k.b 1).hom, db, ← k.comm, sub_comp, reassoc_of% ℓ.dl, zero_comp, sub_zero,
      assoc y (T.i.f 1), T.i.comm_assoc, assoc]
    rfl
  · rw [assoc, ← T.j.comm, ← assoc, sub_eq_zero.mp j, ℓ.dγ]
  · rw [assoc, ← T.k.comm, reassoc_of% r, zero_comp]

/-- Matching principal parts at compressed cutoff gives a receipt:
the differential of the Betti discrepancy comes from compact sections. -/
lemma receipt
    (ℓ : W.Leaf (J.obj K))
    (y : J.obj K ⟶ W.X.X 1)
    (b : K ⟶ Q.B 1)
    (bet : (y ≫ W.i.f 1 - ℓ.lB) ≫ c.B.f 1 ≫ (k.b 1).hom = J.map b)
    (j : (y ≫ W.j.f 1 - ℓ.γ) ≫ c.N.f 1 = 0)
    (r : (y ≫ c.X.f 1) ≫ T.k.f 1 = 0)
    (inj : ∀ Z, Function.Injective (J.map (X := K) (Y := Z))) :
    (b ≫ Q.dB 1) ≫ (Q.seg 2).fst ≫ Q.inc Q.start 2 = b ≫ Q.dB 1 := by
  rw [← assoc, c.betti_residual] at bet
  rw [c.finite_residual] at j
  exact k.leaf_compact (c.leaf ℓ) _ b bet j r inj

end Card
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe
