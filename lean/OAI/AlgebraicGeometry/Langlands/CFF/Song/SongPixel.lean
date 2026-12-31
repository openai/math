module

public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongR
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
import OAI.NumberTheory.Langlands.AG.PointEq

/-! # Restricting equivariant curve tests -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space QC

namespace OAI.AlgebraicGeometry.Langlands.CFF.Song

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k}
  {X Y : Space k} {G : GD X} {H : GD Y}

variable (x : Song D G)

/-- Points specializing from the generic curve point across single edges. -/
def audible : Set X.Pt := {p | ∃ (A : CommAlgCat.{0} k) (_ : IsDomain A)
  (y : X A) (f : A ⟶ D.Gen) (_ : Function.Injective f)
  (a : G.arr D.Gen), G.Edge a x.gen (X.map f y) ∧ p ∈ Set.range (point y)}

theorem audible_subset {s : Set X.Pt} (hc : IsClosed s) (hs : G.Stable s)
    (h : point x.gen ⊥ ∈ s) : x.audible ⊆ s := by
  rintro _ ⟨A,hA,y,f,hf,a,ha,p,rfl⟩
  have e := hs (point a ⊥)
  rw [ptMap_point,ptMap_point,ha.src,ha.tgt,point_map] at e
  refine (show _ ⤳ point y p from Specializes.map ?_ (continuous_point y)).mem_closed hc (e.mp h)
  rw [← PrimeSpectrum.le_iff_specializes]
  intro z hz
  have : z = 0 := hf (by rw [map_zero]; exact hz)
  rw [this]
  exact p.asIdeal.zero_mem

variable {x} {s : Set X.Pt}

def restrict (h : x.audible ⊆ s) : Song D (G.restrict (X.red s).ι) :=
  let gen : (X.red s).space D.Gen := ⟨x.gen, (mem_red_iff _).mpr fun p => h
    ⟨_, inferInstance, x.gen, 𝟙 _, fun _ _ e => e, G.id.app x.gen, by rw [X.map_id]; exact G.edge_id _, p,rfl⟩⟩
  let loc (w) : (X.red s).space (D.Loc w) := ⟨x.loc w, (mem_red_iff _).mpr fun p => h
    ⟨_, inferInstance, x.loc w, D.locGen w, fun _ _ => Subtype.ext,_,x.edge w,p,rfl⟩⟩
  { gen := gen
    loc := loc
    arrow := fun w => ⟨gen, (X.red s).space.map (D.locGen w) (loc w), _, x.edge w⟩
    edge := fun _ => ⟨rfl,rfl⟩
    spread := by
      obtain ⟨S,hs,y,e,g⟩ := x.spread
      refine ⟨S,hs,⟨y,(mem_red_iff _).mpr fun p => h
        ⟨_,inferInstance,y,D.regGen S,fun _ _ => Subtype.ext,G.id.app x.gen,
          by rw [e]; exact G.edge_id _,p,rfl⟩⟩,
        Subtype.ext e,fun w hw => ?_⟩
      obtain ⟨el,ea⟩ := g w hw
      refine ⟨Subtype.ext el, GD.Restrict.Arrow.ext rfl (Subtype.ext ?_) ea⟩
      change X.map _ (x.loc w) = x.gen
      rw [← el, ← X.map_comp]
      exact e }

theorem map_restrict (h : x.audible ⊆ s) :
    (restrict h).map (G.restrictMap _) = x := rfl

variable (x)

def pixel (s : G.Pixel) (h : point x.gen ⊥ ∈ s.set) : Song D s.gd :=
  restrict (x.audible_subset s.closed s.stable h)

theorem map_pixel (s : G.Pixel) (h) : (x.pixel s h).map s.map = x := rfl

def mic : Song D (G.restrict (X.red x.audible).ι) := restrict (Subset.refl _)

/-- Restriction to the audible locus has principal generic point. -/
theorem mic_principal :
    (G.restrict (X.red x.audible).ι).PrincipalPoint (point x.mic.gen ⊥) := by
  intro s hc hs h
  apply eq_univ_of_forall
  intro p
  have hm := (range_red x.audible).subset (mem_range_self p)
  obtain ⟨A,hA,y,f,hf,a,ha,q,e⟩ := hm
  apply x.mic.audible_subset hc hs h
  let z : (X.red x.audible).space A :=
    ⟨y,(mem_red_iff _).mpr fun i => ⟨A,hA,y,f,hf,a,ha,i,rfl⟩⟩
  exact ⟨A,hA,z,f,hf,⟨x.mic.gen,(X.red x.audible).space.map f z,a,ha⟩,
    ⟨rfl,rfl⟩,q,injective_ptMap (X.red x.audible).ι e⟩

end OAI.AlgebraicGeometry.Langlands.CFF.Song
