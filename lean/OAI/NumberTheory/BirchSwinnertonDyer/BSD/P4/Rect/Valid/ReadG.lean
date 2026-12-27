module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Beamer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarBounds

/-!
# Finite section readings

At a star, reading a finite interval is already exact at the interval's
endpoint; the kernel is the section system at the lower cutoff.
Allowing all cutoffs gives a surjection to each finite-support tail.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat Category Filter

attribute [local instance_reducible] Tunnel.id
attribute [local instance_reducible] IP.const PIP.const

universe v
variable {p : Cfg}
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E]
    {X : Raw p C} {Y : Raw p D} {Z : Raw p E}
    {x : Valid X} {y : Valid Y} {z : Valid Z}

namespace Valid
variable (x : Valid X) (s : p.Plays)

def gcSee (d I) : x.gc s d ⟶ IP.const.obj (X.sight.step s I) :=
  x.gcDesc (fun a ↦ IP.const.map (X.see s d a I)) (by
    intro a b ab
    rw [← IP.const.map_comp,x.high_see s d ab])

@[reassoc] lemma highGc_see (d a I) :
    x.highGc s d a ≫ x.gcSee s d I = IP.const.map (X.see s d a I) := by
  unfold gcSee
  exact x.highGc_desc _ (by
    intro a b ab; rw [← IP.const.map_comp,x.high_see s d ab]) _

lemma gcSee_low {d} (I : Slab) (h : d ≤ I.lo) : x.gcSee s d I = 0 :=
  x.gc_ext fun _ ↦ by rw [highGc_see,x.spec.toFrameLaw.see_low s _ I h,Functor.map_zero,comp_zero]

@[reassoc] lemma gcSee_cut {c d} (cd : c ≤ d) (I) :
    x.gcMap (le_refl s) (Aster.canSwitch_same rfl cd) ≫ x.gcSee s d I = x.gcSee s c I := by
  apply x.gc_ext'
  filter_upwards [x.rate.eventually_high s d] with a ha
  rw [x.highGc_map_assoc x.spec (ha.cut cd),highGc_see,highGc_see,
    ← IP.const.map_comp,x.spec.toFrameLaw.carry_see (ha.cut cd)]


def gSee (I) : x.g.obj s ⟶ IP.const.obj (X.sight.step s I) :=
  x.gDesc (fun d ↦ x.gcSee s d I) (fun cd ↦ x.gcSee_cut s cd I)

@[reassoc] lemma gcIn_see (d I) :
    x.gcIn s d ≫ x.gSee s I = x.gcSee s d I :=
  x.gcIn_desc _ (fun cd ↦ x.gcSee_cut s cd I) _

@[reassoc] lemma highG_see (d a I) :
    x.highG s d a ≫ x.gSee s I = IP.const.map (X.see s d a I) := by
  rw [highG,assoc,gcIn_see,highGc_see]

attribute [local instance_reducible] cuts highs
lemma gc_factor {Z} (d) (z : Ind.yoneda.obj Z ⟶ x.gc s d) :
    ∀ᶠ a in atTop, ∃ f, f ≫ x.highGc s d a = z := by
  obtain ⟨a,f,e⟩ := Ind.stage (x.gcColimit s d) z
  filter_upwards [eventually_ge_atTop a] with b h
  exact ⟨f ≫ IP.const.map (X.carry le_rfl d a d b), by
    rw [assoc,x.highGc_inc s d h]; exact e⟩

lemma g_factor {Z} (z : Ind.yoneda.obj Z ⟶ x.g.obj s) :
    ∀ᶠ d in atTop, ∃ f, f ≫ x.gcIn s d = z := by
  obtain ⟨c,f,e⟩ := Ind.stage (x.gColimit s) z
  filter_upwards [eventually_ge_atTop c] with d h
  exact ⟨f ≫ x.gcMap le_rfl (Aster.canSwitch_same rfl h), by
    rw [assoc,x.gcIn_w s h]; exact e⟩


/-- Meromorphic system as a beamer. -/
@[instance_reducible] def beamer : Beamer x x.g where
  see := x.gSee
  turn := by
    intro s t I J h
    apply x.highG_ext'
    filter_upwards with c
    filter_upwards [x.rate.eventually_high s c] with a ha
    obtain ⟨d,u⟩ := (x.rate.eventually_trip h.le ha).exists
    obtain ⟨b,j⟩ := u.exists
    rw [highG_see_assoc,x.highG_map_assoc x.spec j,highG_see,
      ← IP.const.map_comp,← IP.const.map_comp,x.spec.see_turn j]
  thick := by
    intro s t st A B ab f g
    apply x.highG_ext'
    filter_upwards with c
    filter_upwards [x.rate.eventually_high s c] with a ha
    obtain ⟨d,u⟩ := (x.rate.eventually_trip st ha).exists
    obtain ⟨b,j⟩ := u.exists
    rw [highG_see_assoc,x.highG_map_assoc x.spec j,highG_see_assoc,
      ← IP.const.map_comp,x.spec.thick_act j ab f g,IP.const.map_comp,IP.const.map_comp]
  sparse := by
    intro s _ z
    obtain ⟨d,f,rfl⟩ := (x.g_factor s z).exists
    exact ⟨d,fun I h ↦ by rw [assoc,gcIn_see,x.gcSee_low s I h,comp_zero]⟩

section
variable [fl : Flooring p]
/-- Formal meromorphic compact reading. -/
def GR : x.G.diagram ⟶ x.R := x.beamer.read x.G

@[reassoc] lemma GR_probe (i hs a ha) :
    x.GR.app i ≫ x.probe s hs a ha =
      x.G.proj s hs ≫ Pro.const.map (x.beamer.tail s a) :=
  x.beamer.read_probe ..


@[reassoc] lemma GR_cell (i B hi he) :
    x.GR.app i ≫ x.RA.app i ≫ x.cell B hi he = x.beamer.plate x.G B he :=
  x.beamer.read_cell ..


end

lemma ind_exact {U V W : Ind C} {f : U ⟶ V} {g : V ⟶ W}
    (zero : f ≫ g = 0)
    (lift : ∀ {Z} (z : Ind.yoneda.obj Z ⟶ V), z ≫ g = 0 → ∃ k, k ≫ f = z) :
    ExactPair f g := by
  refine ⟨zero, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  change kernel.ι g ≫ cokernel.π f = 0
  refine (Ind.presentationIsColimit (kernel g)).hom_ext fun j ↦ ?_
  obtain ⟨k,h⟩ := lift ((kernel g).presentationι j ≫ kernel.ι g) (by simp)
  erw [← assoc, ← h, assoc,cokernel.condition,comp_zero,comp_zero]


lemma gcSee_ses {c d} (h : c ≤ d) :
    IsSES (x.gcMap (le_refl s) (Aster.canSwitch_same rfl h)) (x.gcSee s d ⟨c,d⟩) := by
  have stage {a} (ha : x.rate.High s d a) :=
    (x.spec.see_ses h ha).map IP.const
  refine ⟨ind_exact ((x.gcSee_cut s h _).trans (x.gcSee_low s _ le_rfl)) ?_,
    mono_of_mono_fac (x.gcIn_w s h), ?_⟩
  · intro Z z e
    obtain ⟨a,ha,j,rfl⟩ :=
      ((x.rate.eventually_high s d).and (x.gc_factor s d z)).exists
    rw [assoc,highGc_see] at e
    exact ⟨(stage ha).lift j e ≫ x.highGc s c a, by
      rw [assoc,x.highGc_map x.spec (ha.cut h),(stage ha).lift_f_assoc]⟩
  · obtain ⟨a,ha⟩ := (x.rate.eventually_high s d).exists
    have := (stage ha).epi
    exact epi_of_epi_fac (x.highGc_see s d a _)

lemma gSee_epi (I : Slab) : Epi (x.gSee s I) := by
  rcases le_total I.lo I.hi with h|h
  · have : Epi (x.gcSee s I.hi I) := (x.gcSee_ses s h).epi
    exact epi_of_epi_fac (x.gcIn_see s I.hi I)
  · exact ⟨fun _ _ _ ↦ (IP.const.map_isZero (x.sight.step_empty s _ h)).eq_of_src ..⟩


@[reassoc] lemma ge_get (a) {I : Slab} (i : a ≤ I.lo) :
    x.beamer.tail s a ≫ (x.E s).get i = x.gSee s I :=
  x.beamer.tail_get s i

@[reassoc] lemma gc_ge_zero (a) : x.gcIn s a ≫ x.beamer.tail s a = 0 :=
  (x.E s).ext fun i ↦ by
    rw [assoc,ge_get,gcIn_see,x.gcSee_low s _ i,zero_comp]

@[reassoc] lemma gc_ge (a d) :
    x.gcIn s d ≫ x.beamer.tail s a =
      x.gcSee s d ⟨a,d⟩ ≫ (x.E s).put a ⟨a,d⟩ := by
  have h : ((x.beamer.packet s a).pre (x.gcIn s d)).Below d :=
    fun _ i ↦ (x.gcIn_see ..).trans (x.gcSee_low s _ i)
  refine (x.E s).ext fun i ↦ ?_
  rw [assoc,ge_get,assoc,Panel.Roll.put_get,← gcIn_see]
  exact (h.one i).symm

lemma ge_epi (a) : Epi (x.beamer.tail s a) := by
  constructor
  intro _ f g h
  refine ((x.panel s).eColim a).hom_ext fun d ↦ ?_
  change (x.E s).put a ⟨a,d⟩ ≫ f = (x.E s).put a ⟨a,d⟩ ≫ g
  rcases le_total a d with ad|da
  · have := (x.gcSee_ses s ad).epi
    rw [← cancel_epi (x.gcSee s d ⟨a,d⟩),← x.gc_ge_assoc,← x.gc_ge_assoc,h]
  · rw [Panel.Roll.put_zero _ da, zero_comp,zero_comp]


lemma ge_ses (a) : IsSES (x.gcIn s a) (x.beamer.tail s a) := by
  refine ⟨ind_exact (x.gc_ge_zero ..) ?_,x.gcIn_mono ..,x.ge_epi ..⟩
  intro _ z e
  obtain ⟨d,ad,f,rfl⟩ := ((eventually_ge_atTop a).and (x.g_factor s z)).exists
  have w : f ≫ x.gcSee s d ⟨a,d⟩ = 0 := by
    rw [← gcIn_see,← ge_get x s a (I := ⟨a,d⟩) le_rfl,← assoc,← assoc,e,zero_comp]
  exact ⟨(x.gcSee_ses s ad).lift f w, by
    rw [← x.gcIn_w s ad,(x.gcSee_ses s ad).lift_f_assoc]⟩

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
