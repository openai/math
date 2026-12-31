module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero

/-! # Sections of constants -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory Function NumberTheory.Langlands.AG Site Topology

variable {X U : Spc} {S : Site} [S.Spatial] {M : Ab}

lemma const_mem_loc (u : U ⟶ X) (s : S.Pt U → M) :
    (const S X M).Mem u s ↔
      ∃ f : U.Pt → M, IsLocallyConstant f ∧ s = fun p => f p.loc := by
  rw [const_mem_iff]
  constructor
  · intro h
    choose t ht using S.loc_surjective U
    have near p := (Pt.near_iff_loc p {q | s q = s p}).mp (h p)
    refine ⟨s ∘ t, (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_), funext fun p => ?_⟩
    · obtain ⟨V,hV,k⟩ := near (t x)
      rw [ht] at hV
      exact Filter.mem_of_superset hV (fun y hy => k (a := t y) (by
        change (t y).loc ∈ V; rwa [ht]))
    · obtain ⟨V,hV,k⟩ := near (t p.loc)
      rw [ht] at hV
      exact k (show p.loc ∈ V from mem_of_mem_nhds hV)
  · rintro ⟨f,h,rfl⟩ p
    exact (Pt.near_iff_loc p {q | f q.loc = f p.loc}).mpr
      ⟨_,(IsLocallyConstant.iff_eventually_eq _).mp h _, fun _ x => x⟩

lemma const_eval_bijective [PreconnectedSpace X.Pt] (p : S.Pt X) :
    Bijective (fun s : (const S X M).Γ => s.val p) := by
  have h (s : (const S X M).Γ) (q : S.Pt X) : s.val q = s.val p := by
    obtain ⟨f,hf,e⟩ := (const_mem_loc (𝟙 X) _).mp s.prop
    rw [e]
    exact hf.apply_eq_of_preconnectedSpace _ _
  exact ⟨fun x y e => Subtype.ext (funext fun q => by rw [h x q,h y q]; exact e),
    fun m => ⟨⟨fun _ => m,const_mem S (𝟙 X) (M := M) m⟩,rfl⟩⟩

lemma const_pullH_zero [PreconnectedSpace X.Pt] [ConnectedSpace U.Pt] (u : U ⟶ X) :
    Bijective ((const S X M).pullH u 0) := by
  let A := const S X M
  obtain ⟨p⟩ := (S.loc_surjective U).nonempty
  have h : Bijective (A.gammaPull u) :=
    ((const_eval_bijective p).of_comp_iff' _).mp (const_eval_bijective (p.map u))
  apply (A.enter_bijective.of_comp_iff _).mp
  exact (congrArg Bijective (funext (A.pullH_enter u))).mpr
    ((A.pull u).enter_bijective.comp h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
