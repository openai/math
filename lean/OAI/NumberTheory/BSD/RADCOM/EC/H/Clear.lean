module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Kill
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Chart
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Deletion
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Localization

/-!
# Localization and affine acyclicity on Čech cohomology

A class restricting to zero on the unit locus of a line section is
annihilated by a power (mapping to a twist). On an affine space
all positive-degree Čech cohomology for a basic cover vanishes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Cech

variable {L : Line X} {s : X.Fn} {U : X.Sub} {V : Bundle X m}
variable {T : ι → X.Sub} {n : ℕ}

private theorem common_den {D : Type} [CommMonoid D] {J : Type} [Finite J]
    (P : J → D → Prop)
    (h : ∀ j, ∃ d, ∀ e, P j (d*e)) : ∃ d, ∀ j, P j d := by
  cases nonempty_fintype J
  choose d hd using h
  refine ⟨∏ j, d j,fun j => ?_⟩
  obtain ⟨e,he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  exact he.symm ▸ hd j e

lemma cxMap_twist_val (hs : s ∈ L.sects) (c : (complex V T).obj n)
    (w : Word ι (n+1)) :
    (((cxMap T (V.mulTwist hs)).f n c) w).val =
      (meet T w).ι.comap s • (c w).val := by
  change (s • (1 : Matrix m m X.Fn)).map (meet T w).ι.comap * (c w).val = _
  rw [Mat.map_smul,Mat.map_one,Matrix.smul_mul,Matrix.one_mul]

section

variable {D : Type} [CommMonoid D] [Finite ι]

private lemma kill_cochain (r : Denoms X D) (hr : r.Defines U) (c : (complex V T).obj n)
    (hc : (cxPull V T U.ι).f n c = 0) :
    ∃ d, (cxMap T (V.mulTwist (r.mem d))).f n c = 0 := by
  obtain ⟨d,hd⟩ := common_den (fun w : Word ι (n+1) =>
    fun d => (meet T w).ι.comap (r.s d) • (c w).val = 0) (fun w => by
      let R := meet T w
      obtain ⟨d,dd⟩ := (r.pull R.ι).annihilate (c w).property (fun x hx => by
        have hy : U x.1 := (hr.pull R.ι x).mpr hx
        change read ((cxPull V T U.ι).f n c) w ⟨x.1,hy⟩ x.2 = _
        rw [hc,read_zero])
      change (meet T w).ι.comap (r.s d) • _ = 0 at dd
      exact ⟨d,fun e => by rw [mul_comm,map_mul,map_mul,mul_smul,dd,smul_zero]⟩)
  exact ⟨d,funext fun w => Subtype.ext ((cxMap_twist_val (r.mem d) c w).trans (hd w))⟩

private lemma clear_sect (r : Denoms X D) (hr : r.Defines U) (b : X.Bounded)
    (V : Bundle X m) {f : Matrix m Unit U.space.Fn} (hf : f ∈ (V.pull U.ι).sects) :
    ∃ d, ∃ g ∈ (V.twist (r.L d)).sects, g.map U.ι.comap = U.ι.comap (r.s d) • f := by
  refine r.clear b hr (Bundle.free _ Unit) V ?_
  rw [Bundle.pull_free]
  exact hf

private lemma extend_one (r : Denoms X D) (hr : r.Defines U) (V : Bundle X m)
    (R : X.Sub) (b : R.space.Bounded)
    (z : ((V.pull U.ι).pull (R.pull U.ι).ι).sects) :
    ∃ d, ∀ e, ∃ g ∈ ((V.twist (r.L (d*e))).pull R.ι).sects,
      g.map (R.pullHom U.ι).comap =
        (R.pull U.ι).ι.comap (U.ι.comap (r.s (d*e))) • z.val := by
  let j := (R.swapIso U).hom
  let i := (U.swapIso R).hom
  have hz : z.val.map j.comap ∈ ((V.pull R.ι).pull (U.pull R.ι).ι).sects :=
    ((V.pull U.ι).pull (R.pull U.ι).ι).Γpull j z |>.property
  obtain ⟨d,g,hg,k⟩ := clear_sect (r.pull R.ι) (hr.pull R.ι) b
    (V.pull R.ι) hz
  have k' : g.map (R.pullHom U.ι).comap = (R.pull U.ι).ι.comap (U.ι.comap (r.s d)) • z.val :=
    (congrArg (fun m => Matrix.map m i.comap) k).trans (Mat.map_smul ..)
  refine ⟨d,fun e => ⟨R.ι.comap (r.s e) • g,?_,?_⟩⟩
  · rw [r.mul,←Bundle.twist_twist]
    rw [Bundle.pull_twist,Bundle.pull_twist]
    exact (Bundle.smul_mem ((r.pull R.ι).mem e) hg : _)
  · rw [Mat.map_smul,k',smul_smul,mul_comm d,map_mul,map_mul,map_mul]
    rfl

omit [Finite ι] in
private lemma cxMap_twist_comap_val (hs : s ∈ L.sects) (u : Y ⟶ X) {T : ι → Y.Sub}
    (c : (complex (V.pull u) T).obj n) (w : Word ι (n+1)) :
    (((cxMap T (Bundle.comap_mem u (V.mulTwist hs))).f n c) w).val =
      (meet T w).ι.comap (u.comap s) • (c w).val := by
  change ((s • (1 : Matrix m m X.Fn)).map u.comap).map (meet T w).ι.comap * (c w).val = _
  rw [Mat.map_smul,Mat.map_one,Mat.map_smul,Mat.map_one,Matrix.smul_mul,Matrix.one_mul]

private lemma extend_cochain (r : Denoms X D) (hr : r.Defines U)
    (b : ∀ w : Word ι (n+1), (meet T w).space.Bounded)
    (z : (complex (V.pull U.ι) (pull T U.ι)).obj n) :
    ∃ d c, (cxPull (V.twist (r.L d)) T U.ι).f n c =
      (cxMap _ (Bundle.comap_mem U.ι (V.mulTwist (r.mem d)))).f n z := by
  obtain ⟨d,hd⟩ := common_den
    (fun w : Word ι (n+1) => fun d =>
      ∃ g ∈ ((V.twist (r.L d)).pull (meet T w).ι).sects,
        g.map ((meet T w).pullHom U.ι).comap =
          (meet (pull T U.ι) w).ι.comap (U.ι.comap (r.s d)) • (z w).val)
    (fun w => extend_one r hr V (meet T w) (b w) (z w))
  choose g hg k using hd
  exact ⟨d,fun w => ⟨g w,hg w⟩,funext fun w =>
    Subtype.ext ((k w).trans (cxMap_twist_comap_val (r.mem d) U.ι z w).symm)⟩

end

/-! Specialize to clearing powers. -/

lemma clear_strict [Finite ι] (hs : s ∈ L.sects) {x : HC V T n}
    (z : (complex V T).Z n) (hz : cl V T n z = x)
    (h : (cxPull V T (L.D hs).ι).f n z.val = 0) :
    ∃ k : ℕ, Kills x (V.twist (k • L)) (s^k • 1) := by
  obtain ⟨d,hd⟩ := kill_cochain (.powers hs) (Denoms.powers_defines hs) z.val h
  exact ⟨d.toAdd,.of_rep (V.mulTwistPow hs d.toAdd) z hz hd⟩

lemma extend_cochain_pow [Finite ι] (hs : s ∈ L.sects)
    (b : ∀ w : Word ι (n+1), (meet T w).space.Bounded)
    (z : (complex (V.pull (L.D hs).ι) (pull T (L.D hs).ι)).obj n) :
    ∃ k : ℕ, ∃ c, (cxPull (V.twist (k • L)) T (L.D hs).ι).f n c =
      (cxMap _ (Bundle.comap_mem (L.D hs).ι (V.mulTwistPow hs k))).f n z :=
  extend_cochain (.powers hs) (Denoms.powers_defines hs) b z

lemma clear_pow [X.Admissible] (hT : BasicCover T) (hs : s ∈ L.sects)
    (x : HC V T n) (h : cPull V T (L.D hs).ι n x = 0) :
    ∃ k : ℕ, Kills x (V.twist (k • L)) (s^k • 1) := by
  have := hT.finite
  obtain ⟨z,rfl⟩ := cl_surj x
  rw [pull_cl] at h
  cases n with
  | zero => exact clear_strict hs z rfl ((cl_zero_iff _).mp h)
  | succ n =>
    obtain ⟨d,hd⟩ := (cl_succ_zero_iff _).mp h
    obtain ⟨k,c,hc⟩ := extend_cochain_pow hs (fun w =>
      have := (basic_meet hT.basic w).admissible
      Admissible.bounded _) d
    obtain ⟨z',hz',hz0⟩ := adjust _ z hd (V.mulTwistPow hs k) c hc
    obtain ⟨j,hj⟩ := clear_strict hs z' hz' hz0
    exact ⟨k+j,hj.pow_step hs⟩

/-! Affine vanishing. -/

/-- On an affine space, restriction of a Čech class along any basic
cover detects zero. -/
lemma eq_zero_affine (hX : X.IsAffine) (hT : BasicCover T)
    {F : κ → X.Sub} (hc : Covers F) (hb : ∀ j, (F j).Basic)
    (x : HC V T n) (h : ∀ j, cPull V T (F j).ι n x = 0) : x = 0 := by
  have := hX.admissible
  refine of_killIdeal (hX.ideal_eq_top _ ?_)
  intro R y
  obtain ⟨j,hj⟩ := hc y
  obtain ⟨M,f,hf,e⟩ := hb j
  have hz := h j
  rw [e] at hz hj
  obtain ⟨k,hk⟩ := clear_pow hT hf x hz
  obtain ⟨t,ht,ut⟩ := hX.exists_unit_sect (-(k • M)) y
  refine ⟨⟨f^k * t,Line.pair_reg (Line.pow_mem hf k) ht⟩, hk.dual ht, ?_⟩
  change IsUnit ((f ^ k : X.Fn) y * t y)
  rw [Fn.pow_apply]
  exact ((show IsUnit (f y) from hj).pow k).mul ut

/-- Basic covers of affine spaces are Čech-acyclic. -/
theorem exactCover_of_affine (hX : X.IsAffine) (V : Bundle X m) (hT : BasicCover T) :
    ExactCover V T := by
  refine fun n hn => ⟨fun x y => sub_eq_zero.mp (eq_zero_affine hX hT hT.covers hT.basic _ ?_)⟩
  intro i
  have := exactOn_self V (T := T) i n hn
  exact Subsingleton.elim ..

end Cech
end OAI.NumberTheory.BSD.RADCOM.AG
