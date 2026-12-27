module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Clearance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [IntegralCat C]

def DSeq.Integral (X : DSeq C) : Prop := ∀ x, IntObj (X.obj x)

def Mat.Integral {X Y : DSeq C} (F : Mat X Y) : Prop :=
  ∀ y x, IntMap (F y x)

namespace Mat.Integral

variable {X Y : DSeq C} {F G : Mat X Y}

theorem nsmul_of_dvd {d e : ℕ} (h : (d • F).Integral) (he : d ∣ e) :
    (e • F).Integral := fun y x => IntMap.nsmul_of_dvd (h y x) he

theorem add (h : F.Integral) (k : G.Integral) : (F+G).Integral :=
  fun y x => (h y x).add (k y x)

theorem neg (h : F.Integral) : (-F).Integral :=
  fun y x => (h y x).neg

theorem sum {I : Type*} {s : Finset I} {F : I → Mat X Y} (h : ∀ i ∈ s, (F i).Integral) :
    (∑ i ∈ s, F i).Integral := by
  intro y x
  rw [Mat.sum_apply]
  exact IntMap.sum fun i hi => h i hi y x

end Mat.Integral

variable [RankCat C] {I : Type}

/-- Integral arithmetic depth estimate. -/
abbrev IRWt (T : TameSys C) (r : Regime) (u : I → ℝ) (l : I → Label)
    {X Y : I → DSeq C} (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  RWt T.integral r u l F

structure SRWt (T : TameSys C) (r : Regime) (u : I → ℝ) (l : I → Label)
    {X Y : I → DSeq C} (F : ∀ i, Mat (X i) (Y i)) : Prop extends RWt T r u l F where
  source_int : ∀ i, (X i).Integral
  target_int : ∀ i, (Y i).Integral
  clear : Clearance u (fun i d => (d • F i).Integral)

abbrev SRBound (T : TameSys C) (r : Regime) (l : Label) {X Y : DSeq C} (F : Mat X Y) :=
  SRWt T r (fun _ : Unit => 0) (fun _ => l) (fun _ => F)

def IsSRMap (T : TameSys C) (r : Regime) {X Y : DSeq C} (F : Mat X Y) : Prop :=
  ∃ l, SRBound T r l F

/-- Integral depth category. -/
abbrev ICat (T : TameSys C) (r : Regime) := RCat T.integral r

abbrev smat (T : TameSys C) (r : Regime) :
    MatSystem C {X : DSeq C // RSeq T.integral X} where
  seq := Subtype.val
  good := IsSRMap T r

/-- Strong depth category (morphisms cleared by a scalar). -/
abbrev SCat (T : TameSys C) (r : Regime) := (smat T r).Cat

variable {T : TameSys C} {r r' : Regime}

abbrev SCat.of (X : DSeq C) (h : RSeq T.integral X) : SCat T r := ⟨X,h⟩

theorem MatSystem.Cat.iseq (X : SCat T r) : RSeq T.integral X.seq := X.out.property

theorem MatSystem.Hom.srbound {X Y : SCat T r} (f : X ⟶ Y) :
    ∃ l, SRBound T r l f.mat :=
  f.good

theorem SRWt.isSRMap {X Y : DSeq C} {F : Mat X Y} {l}
    (h : SRBound T r l F) : IsSRMap T r F := ⟨_,h⟩

variable {u v : I → ℝ} {l m : I → Label} {X Y Z : I → DSeq C} {F G : ∀ i, Mat (X i) (Y i)}

omit [RankCat C] in section

theorem RTame.of_integral (h : RTame T.integral u X) : RTame T u X :=
  ⟨h.format, h.obj.1⟩

theorem RTame.int (h : RTame T.integral u X) (i : I) : (X i).Integral :=
  fun x => h.obj.2 ⟨i,x⟩

theorem RTame.integral (h : RTame T u X) (k : ∀ i, (X i).Integral) :
    RTame T.integral u X :=
  ⟨h.format, h.obj, fun _ => k _ _⟩

end

theorem RWt.of_integral (h : IRWt T r u l F) : RWt T r u l F :=
  ⟨h.source.of_integral, h.target.of_integral, h.entries.1, h.charge⟩

theorem RWt.int (h : IRWt T r u l F) (i : I) : (F i).Integral :=
  fun y x => h.entries.2 ⟨i,x,y⟩

theorem RWt.integral (h : RWt T r u l F)
    (hX : ∀ i, (X i).Integral) (hY : ∀ i, (Y i).Integral) (k : ∀ i, (F i).Integral) :
    IRWt T r u l F :=
  ⟨h.source.integral hX, h.target.integral hY, ⟨h.entries, fun _ => k _ _ _⟩, h.charge⟩

theorem RWt.strong (h : IRWt T r u l F) : SRWt T r u l F :=
  ⟨h.of_integral, h.source.int, h.target.int,
    .const Nat.one_pos (fun i => by rw [one_smul]; exact h.int i)⟩

theorem IsSRMap.toR {X Y : DSeq C} {F : Mat X Y}
    (h : IsSRMap T r F) : IsRMap T r F :=
  let ⟨_,k⟩ := h
  k.toRWt.isRMap

theorem IsRMap.strong {X Y : DSeq C} {F : Mat X Y}
    (h : IsRMap T.integral r F) : IsSRMap T r F :=
  let ⟨_,k⟩ := h
  k.strong.isSRMap

namespace SRWt

theorem isource (h : SRWt T r u l F) : RTame T.integral u X :=
  h.source.integral h.source_int
theorem itarget (h : SRWt T r u l F) : RTame T.integral u Y :=
  h.target.integral h.target_int

theorem congr (h : SRWt T r u l F) (e : ∀ i, F i = G i) : SRWt T r u l G :=
  funext e ▸ h

theorem weaken (h : SRWt T r u l F) (e : ∀ i, l i ≤ m i) :
    SRWt T r u m F :=
  { h with toRWt := h.toRWt.weaken e }

variable [T.Law]

theorem relax (h : SRWt T r u l F) (e : r ≤ r') : SRWt T r' u l F :=
  { h with toRWt := h.toRWt.relax e }

theorem reindex (h : SRWt T r u l F) {J : Type} (e : J → I) :
    SRWt T r (fun i => u (e i)) (fun i => l (e i)) (fun i => F (e i)) :=
  ⟨h.toRWt.reindex e, fun _ => h.source_int _, fun _ => h.target_int _, h.clear.reindex e⟩

theorem mono (h : SRWt T r u l F) (hv : Poly v u) : SRWt T r v l F :=
  { h with toRWt := h.toRWt.mono hv, clear := h.clear.mono hv }

theorem bound (h : SRWt T r u l F) (i : I) : SRBound T r (l i) (F i) :=
  (h.reindex (fun _ : Unit => i)).mono (.const _ _)

theorem const {X Y : DSeq C} {l} {F : Mat X Y}
    (h : SRBound T r l F) (u : I → ℝ) :
    SRWt T r u (fun _ => l) (fun _ => F) :=
  (h.reindex (fun _ : I => ())).mono (.const _ _)

theorem zero (h : RTame T.integral u X) (k : RTame T.integral u Y) :
    SRWt T r u l (fun i => (0 : Mat (X i) (Y i))) :=
  RWt.strong (.zero h k)

theorem id (h : RTame T.integral u X) :
    SRWt T r u (fun _ => Label.basic) (fun i => Mat.id (X i)) :=
  RWt.strong (.id h)

theorem neg (h : SRWt T r u l F) : SRWt T r u l (fun i => -F i) :=
  ⟨h.toRWt.neg, h.source_int, h.target_int, h.clear.imp fun _ _ _ hi => by
    rw [smul_neg]; exact hi.neg⟩

theorem add (h : SRWt T r u l F) (k : SRWt T r u l G) :
    SRWt T r u l (fun i => F i + G i) :=
  ⟨h.toRWt.add k.toRWt, h.source_int, h.target_int, h.clear.mul k.clear fun _ _ _ hi ki => by
    rw [smul_add]
    exact (hi.nsmul_of_dvd (dvd_mul_right ..)).add (ki.nsmul_of_dvd (dvd_mul_left ..))⟩

theorem add_sup (h : SRWt T r u l F) (k : SRWt T r u m G) :
    SRWt T r u (fun i => l i ⊔ m i) (fun i => F i + G i) :=
  (h.weaken (fun _ => le_sup_left)).add (k.weaken fun _ => le_sup_right)

theorem sub (h : SRWt T r u l F) (k : SRWt T r u l G) :
    SRWt T r u l (fun i => F i - G i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mask (h : SRWt T r u l F) (k : ∀ i y x, G i y x = F i y x ∨ G i y x = 0) :
    SRWt T r u l G :=
  ⟨h.toRWt.mask k, h.source_int, h.target_int, h.clear.imp fun i _ _ hi y x => by
    rw [Mat.nsmul_apply]
    rcases k i y x with e | e
    · rw [e]; exact hi y x
    · rw [e, smul_zero]; exact .zero⟩

theorem glue (p : I → Prop)
    (hp : SRWt T r (fun i : {i // p i} => u i) (fun i => l i) (fun i => F i))
    (hn : SRWt T r (fun i : {i // ¬p i} => u i) (fun i => l i) (fun i => F i)) :
    SRWt T r u l F where
  toRWt := .glue p hp.toRWt hn.toRWt
  source_int i := by
    by_cases h : p i
    · exact hp.source_int ⟨i,h⟩
    · exact hn.source_int ⟨i,h⟩
  target_int i := by
    by_cases h : p i
    · exact hp.target_int ⟨i,h⟩
    · exact hn.target_int ⟨i,h⟩
  clear := .glue p (fun _ _ _ he hd => hd.nsmul_of_dvd he) hp.clear hn.clear

theorem sum (hX : RTame T.integral u X) (hY : RTame T.integral u Y)
    {J : I → Type} [∀ i, Fintype (J i)] {F : ∀ i, J i → Mat (X i) (Y i)}
    (hc : Moderate u fun i => Fintype.card (J i))
    (h : SRWt T r (fun p : Σ i, J i => u p.1) (fun p => l p.1) (fun p => F p.1 p.2)) :
    SRWt T r u l (fun i => ∑ j, F i j) where
  toRWt := .sum hX.of_integral hY.of_integral hc h.toRWt
  source_int := hX.int
  target_int := hY.int
  clear := (Clearance.sigma (b := fun i j d => (d • F i j).Integral) h.clear).imp fun _ _ _ hi => by
    rw [Finset.smul_sum]
    exact .sum fun j _ => hi j

end SRWt

variable [T.Law]

omit [IntegralCat C] in
theorem RWt.nsmul (h : RWt T r u l F) (n : I → ℕ) (hn : Moderate u fun i => n i) :
    RWt T r u l (fun i => n i • F i) := by
  simpa using RWt.sum (F := fun i (_ : Fin (n i)) => F i)
    h.source h.target (by simpa using hn) (h.reindex Sigma.fst)

omit [IntegralCat C] in
theorem RBound.nsmul {X Y : DSeq C} {l} {F : Mat X Y} (h : RBound T r l F) (n : ℕ) :
    RBound T r l (n • F) :=
  RWt.nsmul h _ (.const ..)

theorem SRWt.integral_bound (h : SRWt T r u l F) (i : I) {d : ℕ}
    (hd : (d • F i).Integral) : RBound T.integral r (l i) (d • F i) :=
  ((h.toRWt.bound i).nsmul d).integral (fun _ => h.source_int i) (fun _ => h.target_int i)
    (fun _ => hd)

variable [T.RankComplete] [T.integral.RankComplete]

namespace SRWt

theorem clear_comp {G : ∀ i, Mat (Y i) (Z i)}
    (h : SRWt T r u l F) (k : SRWt T r u m G) :
    Clearance u (fun i d => (d • (F i).comp (G i)).Integral) := by
  refine h.clear.mul k.clear fun i d e hd he => ?_
  have a := h.integral_bound i hd
  have b := k.integral_bound i he
  have p := h.toRWt.bound i
  have q := k.toRWt.bound i
  rw [mul_smul, ← Mat.comp_smul e (p.pair q), ← Mat.smul_comp d (p.pair (q.nsmul _))]
  exact (a.comp b).int ()

theorem comp {G : ∀ i, Mat (Y i) (Z i)}
    (h : SRWt T r u l F) (k : SRWt T r u m G)
    (hl : RRegular u l) (hm : RRegular u m) :
    SRWt T r u (fun i => l i * m i) (fun i => (F i).comp (G i)) :=
  ⟨h.toRWt.comp k.toRWt hl hm, h.source_int, k.target_int, h.clear_comp k⟩

theorem comp_L {G : ∀ i, Mat (Y i) (Z i)}
    (h : SRWt T .L u l F) (k : SRWt T .L u m G)
    (hl : Regular u l) (hm : Regular u m) :
    SRWt T .L u (fun i => l i * m i) (fun i => (F i).comp (G i)) :=
  ⟨h.toRWt.comp_L k.toRWt hl hm, h.source_int, k.target_int, h.clear_comp k⟩

end SRWt

theorem SRBound.comp {X Y Z : DSeq C} {F : Mat X Y} {G : Mat Y Z} {l m}
    (h : SRBound T r l F) (k : SRBound T r m G) :
    SRBound T r (l * m) (F.comp G) :=
  SRWt.comp h k (.const ..) (.const ..)

instance : (smat T r).Law where
  isTop := inferInstance
  id a := ⟨_, .id a.property⟩
  zero a b := ⟨Label.basic, .zero a.property b.property⟩
  add := by rintro _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.add_sup k⟩
  neg := by rintro _ _ _ ⟨_,h⟩; exact ⟨_, h.neg⟩
  comp := by rintro _ _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, h.comp k⟩
  pair h k := h.toR.pair k.toR
  triple h k t := h.toR.triple k.toR t.toR

variable (T)

/-- Inclusion of the integral category in the strong one. -/
abbrev ICat.strong (r : Regime) : ICat T r ⥤ SCat T r where
  obj X := ⟨X.out⟩
  map f := ⟨f.mat, IsRMap.strong f.good⟩

/-- Inclusion of the strong category in the ambient one. -/
abbrev SCat.forget (r : Regime) : SCat T r ⥤ RCat T r where
  obj X := RCat.of X.seq X.iseq.of_integral
  map f := ⟨f.mat, IsSRMap.toR f.good⟩

abbrev SCat.up (e : r ≤ r') : SCat T r ⥤ SCat T r' where
  obj X := ⟨X.out⟩
  map f := ⟨f.mat, by obtain ⟨_,h⟩ := f.srbound; exact ⟨_, h.relax e⟩⟩

instance : (ICat.strong T r).Additive where
  map_add := by intros; rfl

instance : (ICat.strong T r).Faithful where
  map_injective h := by
    have k := congrArg MatSystem.Hom.mat h
    exact MatSystem.hom_ext k

instance : (SCat.forget T r).Additive where
  map_add := by intros; rfl

instance : (SCat.forget T r).Faithful where
  map_injective h := by
    have k := congrArg MatSystem.Hom.mat h
    exact MatSystem.hom_ext k

instance (e : r ≤ r') : (SCat.up T e).Additive where
  map_add := by intros; rfl

instance (e : r ≤ r') : (SCat.up T e).Faithful where
  map_injective h := by
    have k := congrArg MatSystem.Hom.mat h
    exact MatSystem.hom_ext k

variable {T} [Linear ℚ C] [T.Scalars ℚ]

omit [T.Law] [T.RankComplete] [T.integral.RankComplete] in
theorem SRWt.smul (h : SRWt T r u l F) (q : ℚ) :
    SRWt T r u l (fun i => q • F i) where
  toRWt := h.toRWt.smul q
  source_int := h.source_int
  target_int := h.target_int
  clear := by
    have c : Clearance u (fun _ d => d = q.den) :=
      .const q.den_pos (fun _ => rfl)
    refine c.mul h.clear fun i _ d he hi => ?_
    rw [he, mul_smul, smul_comm d q, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact fun y x => (hi y x).zsmul _

instance : (smat T r).LawLinear ℚ where
  smul := by rintro q _ _ _ ⟨_,h⟩; exact ⟨_, h.smul q⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
