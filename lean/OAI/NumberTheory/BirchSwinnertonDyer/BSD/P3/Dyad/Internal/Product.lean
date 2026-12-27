module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Shear

/-!
# Strict inclusions, products and quotients in the germ category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable {X Y Z W : Obj G P} {a : ℝ}

def fst : Elt (X.prod Y) ⟶ Elt X := Raw.p1.germ
def snd : Elt (X.prod Y) ⟶ Elt Y := Raw.p2.germ
def inl : Elt X ⟶ Elt (X.prod Y) := Raw.i1.germ
def inr : Elt Y ⟶ Elt (X.prod Y) := Raw.i2.germ

open Raw

theorem direct_fst : Direct p1 (fst : Elt (X.prod Y) ⟶ Elt X) :=
  Preserves.direct (fun _ _ h => (prod_level.mp h).1)

theorem direct_snd : Direct p2 (snd : Elt (X.prod Y) ⟶ Elt Y) :=
  Preserves.direct (fun _ _ h => (prod_level.mp h).2)

theorem Raw.strict_i1 : (i1 : Raw X (X.prod Y)).Strict := by
  intro a z
  simp [prod_level]

theorem Raw.strict_i2 : (i2 : Raw Y (X.prod Y)).Strict := by
  intro a z
  simp [prod_level]

theorem direct_inl : Direct i1 (inl : Elt X ⟶ Elt (X.prod Y)) := strict_i1.direct
theorem direct_inr : Direct i2 (inr : Elt Y ⟶ Elt (X.prod Y)) := strict_i2.direct

@[reassoc (attr := simp)]
theorem inl_fst : (inl (Y := Y)) ≫ fst = 𝟙 (Elt X) :=
  (direct_inl.comp direct_fst).congr (Direct.id X) (fun _ => rfl)

@[reassoc (attr := simp)]
theorem inl_snd : inl ≫ snd = (0 : Elt X ⟶ Elt Y) :=
  (direct_inl.comp direct_snd).congr Direct.zero (fun _ => rfl)

@[reassoc (attr := simp)]
theorem inr_fst : inr ≫ fst = (0 : Elt Y ⟶ Elt X) :=
  (direct_inr.comp direct_fst).congr Direct.zero (fun _ => rfl)

@[reassoc (attr := simp)]
theorem inr_snd : (inr (X := X)) ≫ snd = 𝟙 (Elt Y) :=
  (direct_inr.comp direct_snd).congr (Direct.id Y) (fun _ => rfl)

theorem prod_total (X Y : Obj G P) :
    fst ≫ inl + snd ≫ inr = 𝟙 (Elt (X.prod Y)) :=
  ((direct_fst.comp direct_inl).add (direct_snd.comp direct_inr)).congr
    (Direct.id _) (by rw [Raw.total]; intros; rfl)

def pair (ξ : Elt X) (η : Elt Y) : Elt (X.prod Y) :=
  inl ξ + inr η

@[simp] theorem fst_pair (ξ : Elt X) (η : Elt Y) : fst (pair ξ η) = ξ := by
  simp [pair,← comp_app]
@[simp] theorem snd_pair (ξ : Elt X) (η : Elt Y) : snd (pair ξ η) = η := by
  simp [pair,← comp_app]

@[simp] theorem pair_eta (z : Elt (X.prod Y)) : pair (fst z) (snd z) = z :=
  app_congr (prod_total X Y) z

theorem prod_ext {x y : Elt (X.prod Y)} (h : fst x = fst y) (k : snd x = snd y) : x = y := by
  rw [← pair_eta x,h,k,pair_eta]

@[simp] theorem inl_app (ξ : Elt X) : inl ξ = pair ξ (0 : Elt Y) := by simp [pair]
@[simp] theorem inr_app (η : Elt Y) : inr η = pair (0 : Elt X) η := by simp [pair,-inl_app]

@[simp] theorem add_pair (x x' : Elt X) (y y' : Elt Y) :
    pair x y + pair x' y' = pair (x+x') (y+y') := by apply prod_ext <;> simp
@[simp] theorem neg_pair (x : Elt X) (y : Elt Y) :
    -(pair x y) = pair (-x) (-y) := by apply prod_ext <;> simp
@[simp] theorem sub_pair (x x' : Elt X) (y y' : Elt Y) :
    pair x y - pair x' y' = pair (x-x') (y-y') := by apply prod_ext <;> simp
@[simp] theorem zero_pair : pair (0 : Elt X) (0 : Elt Y) = 0 := by apply prod_ext <;> simp

@[simp] theorem pair_inj {x x' : Elt X} {y y' : Elt Y} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · exact fun h => ⟨by simpa using congrArg fst h,by simpa using congrArg snd h⟩
  · rintro ⟨rfl,rfl⟩; rfl

@[simp] theorem pair_zero {x : Elt X} {y : Elt Y} :
    pair x y = 0 ↔ x = 0 ∧ y = 0 := by rw [← zero_pair,pair_inj]

theorem Rep.pair {x : Pre X} {ξ} {y : Pre Y} {η}
    (hx : Rep x ξ) (hy : Rep y η) : Rep (x.pair y) (pair ξ η) :=
  (direct_inl hx).add (direct_inr hy)

theorem Level.pair {x : Elt X} {y : Elt Y}
    (hx : Level a x) (hy : Level a y) : Level a (pair x y) :=
  (hx.map inl).add (hy.map inr)

theorem level_prod {z : Elt (X.prod Y)} :
    Level a z ↔ Level a (fst z) ∧ Level a (snd z) :=
  ⟨fun h => ⟨h.map _,h.map _⟩,fun h => by simpa using h.1.pair h.2⟩

@[simp] theorem level_pair {x : Elt X} {y : Elt Y} :
    Level a (pair x y) ↔ Level a x ∧ Level a y := by rw [level_prod,fst_pair,snd_pair]

theorem reflects_inl : Reflects (inl : Elt X ⟶ Elt (X.prod Y)) := strict_i1.reflects
theorem reflects_inr : Reflects (inr : Elt Y ⟶ Elt (X.prod Y)) := strict_i2.reflects
theorem covers_fst : Covers (fst : Elt (X.prod Y) ⟶ Elt X) :=
  fun _ _ h => ⟨_,h.pair Level.zero,fst_pair ..⟩
theorem covers_snd : Covers (snd : Elt (X.prod Y) ⟶ Elt Y) :=
  fun _ _ h => ⟨_,Level.zero.pair h,snd_pair ..⟩

def liftProd (f : Elt Z ⟶ Elt X) (g : Elt Z ⟶ Elt Y) : Elt Z ⟶ Elt (X.prod Y) :=
  f ≫ inl + g ≫ inr

def descProd (f : Elt X ⟶ Elt Z) (g : Elt Y ⟶ Elt Z) : Elt (X.prod Y) ⟶ Elt Z :=
  fst ≫ f + snd ≫ g

def mapProd (f : Elt X ⟶ Elt Z) (g : Elt Y ⟶ Elt W) : Elt (X.prod Y) ⟶ Elt (Z.prod W) :=
  liftProd (fst ≫ f) (snd ≫ g)

@[simp] theorem liftProd_app (f : Elt Z ⟶ Elt X) (g : Elt Z ⟶ Elt Y) (z) :
    liftProd f g z = pair (f z) (g z) := rfl
@[simp] theorem descProd_app (f : Elt X ⟶ Elt Z) (g : Elt Y ⟶ Elt Z) (z) :
    descProd f g z = f (fst z) + g (snd z) := rfl
@[simp] theorem mapProd_app (f : Elt X ⟶ Elt Z) (g : Elt Y ⟶ Elt W) (z) :
    mapProd f g z = pair (f (fst z)) (g (snd z)) := rfl

instance (f : Elt X ⟶ Elt Z) (g : Elt Y ⟶ Elt W) [IsIso f] [IsIso g] :
    IsIso (mapProd f g) :=
  ⟨mapProd (inv f) (inv g),by ext; simp,by ext; simp⟩

theorem Direct.lift {p : Raw Z X} {q : Raw Z Y} {f g}
    (hf : Direct p f) (hg : Direct q g) : Direct (p.lift q) (liftProd f g) := by
  intro _ _ r
  rw [lift_run,liftProd_app]
  exact (hf r).pair (hg r)

theorem Direct.prod {p : Raw X Z} {q : Raw Y W} {f g}
    (hf : Direct p f) (hg : Direct q g) : Direct (p.prod q) (mapProd f g) :=
  (direct_fst.comp hf).lift (direct_snd.comp hg)

theorem Reflects.prod {f : Elt X ⟶ Elt Z} {g : Elt Y ⟶ Elt W}
    (hf : Reflects f) (hg : Reflects g) : Reflects (mapProd f g) := by
  intro a ξ h
  rw [mapProd_app,level_pair] at h
  exact level_prod.mpr ⟨hf h.1,hg h.2⟩

theorem Raw.Strict.prod {p : Raw X Z} {q : Raw Y W}
    (hp : p.Strict) (hq : q.Strict) : (p.prod q).Strict := by
  intro a x
  rw [prod_run,prod_level,Pre.p1_pair,Pre.p2_pair,hp,hq,← prod_level]

/-! ## Strict inclusion calculus -/

namespace Raw

theorem Strict.comp {p : Raw X Y} {q : Raw Y Z} (h : p.Strict) (k : q.Strict) :
    (p.comp q).Strict :=
  fun _ _ => by rw [comp_run,k,h]

def Isometric (p : Raw X Y) : Prop :=
  ∀ i (r : ℝ), 0 < r → ((Y i).ball r).preimage (p i).hom = (X i).ball r

theorem Isometric.preimage {p : Raw X Y} (h : p.Isometric) (s) :
    (Y.std.pack s).preimage p = X.std.pack s :=
  Pack.ext fun _ => h _ _ (Real.exp_pos _)

theorem Isometric.mem {p : Raw X Y} (h : p.Isometric) (s x) :
    p.run x ∈ (Y.std.pack s).body ↔ x ∈ (X.std.pack s).body := by
  rw [← Pack.mem_preimage,h.preimage]

theorem Isometric.strict {p : Raw X Y} (h : p.Isometric) : p.Strict :=
  fun _ _ => exists_congr fun _ => and_congr Iff.rfl (h.mem _ _)

theorem Isometric.prod {p : Raw X Z} {q : Raw Y W} (h : p.Isometric) (k : q.Isometric) :
    (p.prod q).Isometric := by
  intro i r hr
  change _ = ((X i).ball r).prod ((Y i).ball r)
  rw [← h i r hr, ← k i r hr]
  rfl

end Raw

def Embeds (f : Elt X ⟶ Elt Y) : Prop := ∃ p, Strict p ∧ Direct p f

namespace Embeds

variable {f : Elt X ⟶ Elt Y}

theorem id (X : Obj G P) : Embeds (𝟙 (Elt X)) := ⟨_,fun _ _ => by simp,Direct.id X⟩

theorem reflects (h : Embeds f) : Reflects f :=
  let ⟨_,t,d⟩ := h; d.germ ▸ t.reflects

theorem comp (h : Embeds f) {g : Elt Y ⟶ Elt Z} (k : Embeds g) : Embeds (f ≫ g) :=
  let ⟨_,t,d⟩ := h; let ⟨_,s,e⟩ := k; ⟨_,t.comp s,d.comp e⟩

theorem prod (h : Embeds f) {g : Elt Z ⟶ Elt W} (k : Embeds g) :
    Embeds (mapProd f g) :=
  let ⟨_,t,d⟩ := h; let ⟨_,s,e⟩ := k; ⟨_,t.prod s,d.prod e⟩

end Embeds

/-! ## Subexponential size -/

def SubexpRank (X : Obj G P) : Prop :=
  ∃ p : Envelope, ∀ i, (X i).rank ≤ ENNReal.ofReal (p i.n)

namespace SubexpRank
variable [P.Saturated]

theorem finite (hX : SubexpRank X) (i) : (X i).Finite :=
  let ⟨_,hp⟩ := hX
  Ban.finite_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp i))

theorem prod (hX : SubexpRank X) (hY : SubexpRank Y) : SubexpRank (X.prod Y) := by
  obtain ⟨p,hp⟩ := hX
  obtain ⟨q,hq⟩ := hY
  refine ⟨p+q,fun i => (Ban.rank_prod (X i) (Y i)).le.trans ?_⟩
  rw [Envelope.add_apply,ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
  exact add_le_add (hp i) (hq i)

theorem const {A : Ban ℝ P} (hA : A.Finite) : SubexpRank (G := G) ⟨fun _ => A⟩ := by
  refine ⟨.const A.rank.toReal,fun i => ?_⟩
  rw [Envelope.const_apply, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Ban.finite_iff.mp hA)]

end SubexpRank

variable [P.Saturated]

namespace Raw

variable {p : Raw X Y} {q : Raw Y Z}

/-- Cellwise closure is enough for surjectivity onto an exact kernel
(up to a tiny error). -/
private theorem fill_closure (h : ∀ i, Ban.ker (q i) = Ban.range (p i))
    {y} (hy : q.run y = 0) : ∃ x, Y.std.Tiny (y-p.run x) := by
  have t : (Region.push ⊤ p + Y.std).Tiny y := by
    refine Region.tiny_iff.mpr fun a =>
      Pack.body_mono (S := Pack.preimage 0 q) (fun i => ?_) (by simp [hy])
    rw [Pack.preimage_apply]
    change RAb.Part.preimage ⊥ _ ≤ _
    rw [← Ban.part_ker,h,Ban.part_range]
    exact Balls.cl_le _ _ (Real.exp_pos _)
  obtain ⟨_,_,tx,ty,rfl⟩ := Region.add_tiny.mp t
  obtain ⟨x,_,rfl⟩ := Region.push_tiny.mp tx
  exact ⟨x,by simpa⟩

def Projects (q : Raw Y Z) : Prop :=
  ∀ a z, (Y.std.push q).Level a z ↔ Z.std.Level a z

omit [P.Saturated] in
theorem Projects.direct (h : Projects q) : Direct q q.germ :=
  Preserves.direct (fun _ _ hy => (h ..).mp (Region.push_level.mpr ⟨_,hy,rfl⟩))

theorem seqOK (hp : p.Strict) (hq : Projects q)
    (h : ∀ i, Ban.ker (q i) = Ban.range (p i)) :
    SeqOK p.germ q.germ where
  zero := (hp.direct.comp hq.direct).congr Direct.zero fun _ =>
    Ban.range_le_ker_iff.mp (h _).ge
  fill := by
    intro a η ha he
    obtain ⟨y,r⟩ := exists_rep η
    have t : (Y.std.push q).Tiny (q.run y) :=
      fun b => (hq b _).mpr ((he ▸ hq.direct r : Rep (q.run y) 0).tiny b)
    obtain ⟨w,t,e⟩ := Region.push_tiny.mp t
    obtain ⟨x,tx⟩ := fill_closure h (y := y-w) (by rw [map_sub,e,sub_self])
    obtain ⟨ξ,_,u⟩ := hp.rep_of_image (z := x)
      ((r.of_sub (y := y-w) (by simpa)).of_sub tx)
    exact ⟨ξ,hp.reflects (u.symm ▸ ha),u⟩
  left := hp.reflects
  right := by
    intro a η l
    obtain ⟨z,r⟩ := exists_rep η
    obtain ⟨y,hy,rfl⟩ := Region.push_level.mp ((hq a _).mpr (r.level.mp l))
    obtain ⟨_,t⟩ := hy.bdd.rep
    exact ⟨_,t.level.mpr hy,(hq.direct t).unique r⟩

variable (S : ∀ i, (Y i).Space)

def quotient : Obj G P := ⟨fun i => (S i).quot⟩
def proj : Raw Y (quotient S) := ⟨fun i => (S i).π⟩

theorem projects_proj : Projects (proj S) := by
  intro a z
  constructor
  · rintro ⟨b,h,x⟩
    exact ⟨b,h, Pack.body_mono (fun i => (S i).image_le_quot _) x⟩
  · rintro ⟨b,h,x⟩
    obtain ⟨c,k,d⟩ := exists_between h
    exact ⟨c,d,Pack.body_mono (fun i => (S i).quot_le_image
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right k i.T_pos))) x⟩

theorem quotient_rank (hy : SubexpRank Y) : SubexpRank (quotient S) := by
  obtain ⟨_,h⟩ := hy
  refine ⟨_,fun i => le_trans ?_ (h i)⟩
  simpa [quotient,Ban.rk,Ban.range_eq_top_iff.mpr (inferInstance : Epi (S i).π)]
    using Ban.rk_le_source (S i).π

end Raw

theorem Embeds.cokernel {f : Elt X ⟶ Elt Y} (h : Embeds f) (hy : SubexpRank Y) :
    ∃ Z, SubexpRank Z ∧ ∃ g : Elt Y ⟶ Elt Z, SeqOK f g := by
  obtain ⟨p,hp,d⟩ := h
  rw [← d.germ]
  exact ⟨_,quotient_rank _ hy,_,seqOK hp
    (projects_proj (fun i => Ban.range (p i))) (fun _ => Ban.Space.ker_π _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
