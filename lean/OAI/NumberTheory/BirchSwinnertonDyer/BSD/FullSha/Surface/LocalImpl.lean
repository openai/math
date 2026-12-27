module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Tube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.ValPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS.Ratios
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Good tubes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


open CategoryTheory AlgebraicGeometry

namespace Surface

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Model.Pod

open IsLocalRing

variable {X : Surface} {f : R →+* X.K} {M : X.Model f}
variable {q : Nat.Primes} {u : Above q} (D : M.Pod u)


include D

lemma close_sub {r : ℝ} {x y x' y' : X.Pt}
    (c : X.Close u r x x') (d : X.Close u r y y') :
    X.Close u r (x-y) (x'-y') := by
  rcases lt_or_ge r 1 with h|h
  · obtain ⟨_,_,_,p,_,hp⟩ := u.exists_ball_reduction c.nonneg h
    obtain ⟨x,rfl⟩ := D.equiv.surjective x
    obtain ⟨x',rfl⟩ := D.equiv.surjective x'
    obtain ⟨y,rfl⟩ := D.equiv.surjective y
    obtain ⟨y',rfl⟩ := D.equiv.surjective y'
    rw [D.close_iff h p hp] at c d
    rw [← map_sub, ← map_sub,D.close_iff h p hp,map_sub,map_sub,c,d]
  · exact Close.one.mono h

lemma tors {r : ℝ} (hr : r < 1) {x : X.Pt} {n : ℕ} (c : X.Close u r x 0)
    (hx : n • x = 0) (hn : ¬ q.val ∣ n) :
    x = 0 := by
  obtain ⟨_,_,_,p,_,hp⟩ := u.exists_ball_reduction c.nonneg hr
  obtain ⟨x,rfl⟩ := D.equiv.surjective x
  rw [← map_zero D.equiv,D.close_iff hr p hp] at c
  have : n • x = n • (0 : M.G.pt D.a) := D.equiv.injective (by rw [smul_zero,map_zero,map_nsmul,hx])
  rw [M.G.nsmul_ext_local n (u.nat_unit hn) p _ c this,map_zero]


lemma divide {n : ℕ} (hn : ¬ q.val ∣ n) {r : ℝ} {x y : X.Pt}
    (c : X.Close u r (n • x) (n • y)) : ∃ z, n • z = 0 ∧ X.Close u r x (y+z) := by
  rcases le_or_gt 1 r with hr|hr
  · exact ⟨0,smul_zero _,Close.one.mono hr⟩
  obtain ⟨_,_,_,p,_,hp⟩ := u.exists_ball_reduction c.nonneg hr
  obtain ⟨x,rfl⟩ := D.equiv.surjective x
  obtain ⟨y,rfl⟩ := D.equiv.surjective y
  rw [← map_nsmul, ← map_nsmul,D.close_iff hr p hp,map_nsmul,map_nsmul] at c
  have e : D.reduce p (n • y) = n • D.reduce p x := by rw [map_nsmul,c]
  let l := (n • 𝟙 (M.G.bc D.a)).space
  have : Etale l.scheme.left := (M.G.bc D.a).nsmul_etale n (u.nat_unit hn)
  obtain ⟨w,hw,r⟩ := l.val_lift Qbar (f:=.id _) (g:=p) p rfl _ _ e
  change M.G.pt D.a at w
  change n • w = n • y at hw
  refine ⟨D.equiv (w-y), ?_,?_⟩
  · rw [← map_nsmul,smul_sub,hw,sub_self,map_zero]
  · rw [← map_add,add_sub_cancel,D.close_iff hr p hp]
    exact r.symm


open PS

variable {b : X.I}

abbrev sliceVals (x : (slice M.emb b).obj.pt D.a) : X.I → Qbar :=
  u.inc ∘ (ratios M.emb b).app _ x

lemma sliceNormal (x : (slice M.emb b).obj.pt D.a) :
    X.Normal u (D.equiv x.val) (D.sliceVals x) :=
  D.normal (ratios_coords M.emb b x)

lemma exists_slice {x : X.Pt} {z} (h : X.Normal u x z) (hb : z b = 1) :
    ∃ y : (slice M.emb b).obj.pt D.a, D.sliceVals y = z := by
  obtain ⟨x,v,_,hv,rfl⟩ := D.exists_coords _ h
  obtain ⟨y,_,rfl⟩ := PS.exists_slice M.emb b x v hv
    (u.inc_inj (hb.trans (map_one u.inc).symm))
  exact ⟨y,rfl⟩

lemma residue_iff (x y : (slice M.emb b).obj.pt D.a) :
    (slice M.emb b).obj.reduce x = (slice M.emb b).obj.reduce y ↔
    ∀ i, u.abs (D.sliceVals x i - D.sliceVals y i) < 1 := by
  have hi := ratios_injective M.emb b ((residue u.VR).comp D.a)
  rw [← hi.eq_iff]
  exact funext_iff.trans (forall_congr' fun i => by
    rw [Sch.reduce_coords,Sch.reduce_coords,u.residue_VR]; rfl)


lemma tube_iff (x : (slice M.emb b).obj.pt D.a) (w : X.I → Qbar) :
    X.InTube u (D.sliceVals x) b w ↔
    ∃ y, (slice M.emb b).obj.reduce y = (slice M.emb b).obj.reduce x ∧ D.sliceVals y = w := by
  constructor
  · intro h
    obtain ⟨_,c⟩ := h.mem
    obtain ⟨y,rfl⟩ := D.exists_slice (h.normal (D.sliceNormal x) c) h.one
    exact ⟨y,(D.residue_iff ..).mpr h.lt,rfl⟩
  · rintro ⟨y,he,rfl⟩
    refine ⟨⟨_,(D.sliceNormal y).coords⟩,?_,(D.residue_iff ..).mp he⟩
    unfold sliceVals
    rw [Function.comp_apply,ratios_self,map_one]

lemma patch (x : (slice M.emb b).obj.pt D.a) (a : Fin X.g → X.I)
    (h : Sch.Patch (ratios M.emb b ≫ Sch.affineCoord a) x) :
    X.Patch u (D.sliceVals x) b a := by
  constructor
  · intro v hv
    have hi (i) : u.abs (v i) ≤ 1 := by
      simpa using u.add_le (hv i).le ((D.sliceNormal x).small (a i))
    let t : Fin X.g → u.VR := fun i => ⟨v i, hi i⟩
    obtain ⟨y,hy,e⟩ := h.lift t (fun i => (u.residue_VR ..).mpr (hv i))
    exact ⟨_,(D.tube_iff ..).mpr ⟨y,hy,rfl⟩,funext fun i => congrArg u.inc (congrFun e i)⟩

  · intro w w' hw hw' r hr i
    obtain ⟨y,hy,rfl⟩ := (D.tube_iff ..).mp hw
    obtain ⟨z,hz,rfl⟩ := (D.tube_iff ..).mp hw'
    rcases le_or_gt 1 r with hr'|hr'
    · exact (u.sub_le ((D.sliceNormal y).small i) ((D.sliceNormal z).small i)).trans hr'
    obtain ⟨_,_,_,p,_,hp⟩ := u.exists_ball_reduction
      ((u.abs.nonneg _).trans (hr ⟨0,X.pos⟩)) hr'
    have e := congrArg ((ratios M.emb b).app _) (h.unique hy hz p (fun i => (hp ..).mpr (hr i)))
    rw [Sch.NatHom.naturality, Sch.NatHom.naturality] at e
    exact (hp ..).mp (congrFun e i)


lemma param {x : X.Pt} {z} (h : X.Normal u x z) (hb : z b = 1) :
    ∃ a, X.Patch u z b a := by
  have : SmoothOfRelativeDimension X.g (slice M.emb b).obj.scheme.hom := by
    rw [← CategoryTheory.Over.w (slice M.emb b).ι.scheme]
    have : SmoothOfRelativeDimension X.g M.G.space.scheme.hom := M.ab.smoothDim
    rw [← zero_add X.g]
    infer_instance
  obtain ⟨y,rfl⟩ := D.exists_slice h hb
  obtain ⟨a,p⟩ := Sch.exists_patch Qbar (ratios M.emb b) X.g (ratios_injective M.emb b) y
  exact ⟨a,D.patch _ _ p⟩

end Model.Pod

lemma eventually_sound_impl (X : Surface) :
    ∀ᶠ q in cofinite, X.Sound q := by
  obtain ⟨_,_,_,_,M⟩ := X.exists_model
  obtain ⟨M⟩ := M
  filter_upwards [M.eventually_pod] with q h
  let D (u) := (h u).some
  exact {
    sub := fun {u} => (D u).close_sub
    tors := fun {u _ _ _} hr => (D u).tors hr
    divide := fun {u} => (D u).divide
    param := fun {u} => (D u).param
  }

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
