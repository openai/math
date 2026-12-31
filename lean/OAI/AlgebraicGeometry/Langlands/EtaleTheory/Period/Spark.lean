module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Path
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Matches
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Chern

/-! Roots of unity and the two-term Kummer complex. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory NumberTheory.Langlands.AG

variable {X Y : Spc} {n : ℕ}

structure Spark (X : Spc) (n : ℕ) where
  root : Gm.Section X
  kill : n • root = 0

namespace Spark

def cyclic {M : Ab} (x : M) (h : n • x = 0) : Ab.residue n →+ M :=
  (ZMod.lift n ⟨zmultiplesHom _ x, by rw [zmultiplesHom_apply, natCast_zsmul, h]⟩).comp
    ULift.ringEquiv.toAddEquiv.toAddMonoidHom

lemma cyclic_one {M : Ab} (x : M) (h : n • x = 0) : cyclic x h 1 = x := by
  rw [cyclic, AddMonoidHom.comp_apply,
    show ULift.ringEquiv.toAddEquiv.toAddMonoidHom 1 = (1:ZMod n) from rfl]
  rw [← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_smul]

lemma residue_ext {M : Ab} {f g : Ab.residue n →+ M}
    (h : f 1 = g 1) (x) : f x = g x := by
  obtain ⟨i,e⟩ := ZMod.intCast_surjective x.down
  have e' : x = i • (1 : Ab.residue n) := by
    apply ULift.ext
    change _ = i • (1 : ZMod n)
    rw [zsmul_one, e]
  rw [e', map_zsmul, map_zsmul, h]

variable (s : Spark X n)

def pull (f : Y ⟶ X) : Spark Y n :=
  ⟨Gm.res f s.root, by rw [← map_nsmul, s.kill, map_zero]⟩

def angle : (plain X (.residue n)).Hom (Gm X) where
  app u := (Gm.res u).comp (cyclic (M := (Gm X).Ob) s.root s.kill)
  natural _ _ _ := rfl


abbrev km (X : Spc) (n : ℕ) := (Gm.power X n).one
abbrev K (X : Spc) (n : ℕ) := (km X n).fiber

lemma angle_one : item s.angle.one 1 = s.root :=
  cyclic_one (M := (Gm X).Ob) s.root s.kill

lemma angle_zero : (km X n).comp s.angle.one = 0 :=
  cache_ext (residue_ext (by rw [item_comp, angle_one]; exact s.kill))

def kink : (cache X (.residue n)).Hom (K X n) :=
  Path.via s.angle.one s.angle_zero

lemma kink_pull (f : Y ⟶ X) : s.kink.pull f = (s.pull f).kink :=
  cache_ext (residue_ext (by
    rw [item_pull]
    refine Prod.ext ?_ rfl
    change Gm.res f (item s.angle.one 1) = item (s.pull f).angle.one 1
    rw [angle_one, angle_one]
    rfl))

def Lit (x : Tickets X 2 (.residue n)) (z : (Gm X).H zariski 1) : Prop :=
  Matches s.kink x (Path.step (km X n) zariski 1 z)

variable {s}

lemma Lit.pull {x z} (h : s.Lit x z) (f : Y ⟶ X) :
    (s.pull f).Lit ((cache X _).pullH properSite f 2 x) ((Gm X).pullH zariski f 1 z) := by
  unfold Lit at h
  have h := h.pull f
  rw [kink_pull, Path.pull] at h
  exact h

variable [Concrete] [NeZero n]

lemma mu_zero (h : InvertibleOn X n) :
    (km X n).comp (Mu.inclusion h).one = 0 := by
  ext U u i x
  cases i
  · exact Mu.asUnit_killed (h.pull u) x
  · rfl

def glint (h : InvertibleOn X n) : (Mu X n).psh.one.Hom (K X n) :=
  Path.via _ (mu_zero h)

variable (b : Mu.Basis X n)

def rays := b.fromResidue.psh.one.comp (fieldTrip X _).one

def Aligned (s : Spark X n) (b : Mu.Basis X n) : Prop :=
  ∀ p, Gm.geo p s.root = Mu.read n p (b.pt p)

lemma glint_rays (a : s.Aligned b) : (glint b.inv).comp (rays b) = s.kink :=
  cache_ext (residue_ext (by
    refine Prod.ext ?_ rfl
    change Mu.asUnit b.inv (item (rays b) 1) = item s.angle.one 1
    rw [angle_one]
    refine Gm.torsion_ext b.inv (Mu.asUnit_killed ..) s.kill (fun p => ?_)
    rw [Mu.asUnit_geo, a]
    exact congrArg _ (b.scale_one p)))

lemma Lit.ride [IsScheme X] {x} {L : Pic X} (h : s.Lit x (Gm.c zariski L))
    (a : s.Aligned b) (d : Stop X (.residue n)) :
    ride d 2 x = b.toResidue.H 2 (Mu.c b.inv L) := by
  have key : Matches (rays b) x (Mu.c b.inv L) := by
    refine (matches_post (glint b.inv) (fun _ u _ =>
      Path.via_local (mu_zero (b.inv.pull u)) (Mu.ses _).one)).mp ?_
    have hv := Path.via_step (mu_zero b.inv) (Mu.ses b.inv).one 1 (Gm.c etale L)
    rw [glint_rays b a]
    unfold Lit at h
    have q := h.resite Gm.zarEt
    rw [Path.resite] at q
    erw [(Gm.framedZar X).resite_c Gm.zarEt L, ← hv] at q
    exact q
  apply of_ride
  have e : b.toResidue.psh.one.comp (rays b) = (fieldTrip X _).one := by
    refine cache_ext fun x => Subtype.ext (funext fun p => ?_)
    exact congrArg ULift.up (b.coord_scale p x.down)
  rw [← e]
  exact key.post _

end Spark
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
