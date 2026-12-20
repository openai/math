module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Regions

/-!
# Algebraic chart rules on an affine

We use the finite Čech computation of sheaf cohomology and
acyclicity of affine schemes from the seed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {T S : Type} [CommRing T] [CommRing S]
    {X Y : Scheme.{0}} {ι : Type}

open Cx Opposite QC.Cech

variable (g : X ⟶ PSpace ι)

lemma chart_cover : (⨆ i, chart g i) = ⊤ :=
  top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (PSpace.exists_mem_chart (g x))

lemma chart_good (aff : Aff g) : Good (chart g) X.𝒪.self.ab :=
  ⟨chart_cover g,fun s e => X.𝒪.vb_self.qc.acyclicOn (aff s e)⟩

def toSections (s : Finset ι) :
    (algCube g).M s ≃+ Sec (chart g) X.𝒪.self.ab s :=
  (X.secEquiv (region g s)).toAddEquiv

def compareSections :
    NatX (algCube g).diag (QC.Cech.diag (chart g) X.𝒪.self.ab) where
  app _ := single.map 0 (toSections g _).toAddMonoidHom
  naturality _ := single.desc_ext (fun x => single.ext (X.secEquiv_res _ x).symm)

variable [LinearOrder ι] [Fintype ι]

lemma van [IsAffine X] (aff : Aff g) : Subsingleton ((algCube g).cx.H 1) := by
  have : Subsingleton (X.𝒪.self.ab.H 1) := X.𝒪.vb_self.qc.acyclic 1 (by decide)
  have : Subsingleton ((cech (chart g) X.𝒪.self.ab).H 1) :=
    ((chart_good g aff).equiv 1).injective.subsingleton
  exact ((Cube.punctBase ι).qiso_cohNat (f := compareSections g)
    (fun _ => Scaling.Band.qiso_single (toSections g _).bijective) 1).1.subsingleton

lemma solve [IsAffine X] (aff : Aff g) (c : Cocycle g alg) :
    ∃ b : Local g alg, ∀ {T : Type} [CommRing T] x i j hi hj,
      c.val (T := T) trivial x i j hi hj = b.val trivial x j hj - b.val trivial x i hi := by
  obtain ⟨b,e⟩ := (algRule aff).solve (van g aff) c
  exact ⟨b,fun _ _ _ _ _ => e ..⟩

omit [Fintype ι] in
lemma glue_core (a : ∀ i : ι, O g {i})
    (compat : ∀ i j, res g (u := {i,j}) (by simp) (a i) = res g (by simp) (a j)) :
    ∃ z : O g ∅, ∀ i, res g (by simp) z = a i := by
  let U (i : ι) := region g {i}
  have cover : region g ∅ ≤ ⨆ i, U i := by
    simp [U,region,chart_cover]
  refine (X.sheaf.existsUnique_gluing' U _ (fun _ => homOfLE
    (region_anti g (Finset.empty_subset _))) cover a ?_).exists
  intro i j
  have eq : U i ⊓ U j = region g {i,j} := by
    apply SetLike.ext
    simp [U,region,mem_inter]
  suffices h : ∀ (V : X.Opens), V = region g {i,j} → ∀ (b : V ≤ U i) (c : V ≤ U j),
      X.presheaf.map (homOfLE b).op (a i) = X.presheaf.map (homOfLE c).op (a j)
    from h _ eq inf_le_left inf_le_right
  rintro _ rfl _ _
  exact compat i j

lemma global_value (aff : Aff g) (b : Local g alg) (compat : b.Compatible) :
    ∃ z : O g ∅, ∀ {T : Type} [CommRing T] (x : Sp T ⟶ X) i hi,
      b.val trivial x i hi = ev g x ∅ (by simp [On]) z := by
  obtain ⟨w,h⟩ := (algRule aff).exists_node b
  let a (i : ι) : O g {i} := (algCube g).coord {i} w
  have eq {T : Type} [CommRing T] (x : Sp T ⟶ X) (i : ι) (hi) :
      b.val trivial x i hi = ev g x {i} (by simp [On,hi]) (a i) :=
    (h trivial x i hi).symm
  have c (i j : ι) : res g (u := {i,j}) (by simp) (a i) = res g (by simp) (a j) := by
    refine (algRule aff).detect (by simp) (fun _ x hx => ?_)
    have e := compat trivial x i j (hx _ (by simp)) (hx _ (by simp))
    rw [eq,eq] at e
    change ev g x _ hx _ = ev g x _ hx _
    rw [ev_res,ev_res]
    exact e
  obtain ⟨z,e⟩ := glue_core g a c
  exact ⟨z,fun x i hi => by rw [eq,← e,ev_res]⟩

lemma glues {R : Type} [CommRing R] (g : Sp R ⟶ PSpace ι) (aff : Aff g) : Glues alg g := by
  intro b compat
  obtain ⟨z,e⟩ := global_value g aff b compat
  refine ⟨ev g (𝟙 _) ∅ (by simp [On]) z, fun _ x i hi => ?_⟩
  rw [e]
  exact (ev_nat (Sp.pre x) (by simp) z).symm

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
