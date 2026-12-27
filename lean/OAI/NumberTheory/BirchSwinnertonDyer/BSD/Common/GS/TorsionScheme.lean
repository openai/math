module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors

/-!
# Torsion subgroup schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.Common.GS

variable {R S : Type} [CommRing R] [CommRing S] {a : R →+* S}
variable (G : GS R)

/-- Scheme kernel of multiplication by `n`. Its points are definitionally
`ntors (G.pt a) n`. -/
@[instance_reducible]
def tors (n : ℕ) : GS R := ker (n • 𝟙 G)

lemma bc_tors (n : ℕ) (a : R →+* S) : (G.tors n).bc a = (G.bc a).tors n := rfl
lemma pt_tors (n : ℕ) (a : R →+* S) : (G.tors n).pt a = ntors (G.pt a) n := rfl

@[instance_reducible]
def torsι (n : ℕ) : G.tors n ⟶ G := kerι _

instance (n : ℕ) : Mono (G.torsι n) := inferInstanceAs (Mono (kerι (n • 𝟙 G)))

variable {G} {m n : ℕ} {H L : GS R}

@[simp] lemma torsι_app (x : (G.tors n).pt a) : (G.torsι n).app a x = x.val := rfl

@[simp] lemma tors_val_nsmul (x : (G.tors n).pt a) : n • x.val = 0 := x.property

@[simp] lemma tors_nsmul (x : (G.tors n).pt a) : n • x = 0 :=
  Subtype.ext x.property

@[simp] lemma tors_killed (G : GS R) (n : ℕ) : n • 𝟙 (G.tors n) = 0 :=
  hom_ext fun _ => tors_nsmul

@[simp] lemma torsι_nsmul (G : GS R) (n : ℕ) : n • G.torsι n = 0 :=
  hom_ext fun _ => tors_val_nsmul

@[instance_reducible]
def torsLift (f : G ⟶ H) (hf : n • f = 0) : G ⟶ H.tors n :=
  kerLift f (by simp [hf])

@[reassoc (attr := simp)] lemma torsLift_ι (f : G ⟶ H) (hf : n • f = 0) :
    torsLift f hf ≫ H.torsι n = f := rfl

lemma isIso_torsι (h : n • 𝟙 G = 0) : IsIso (G.torsι n) :=
  ⟨torsLift (𝟙 G) h, (cancel_mono (G.torsι n)).mp (by simp), rfl⟩

lemma isZero_tors_one (G : GS R) : IsZero (G.tors 1) :=
  (IsZero.iff_id_eq_zero _).mpr (by simpa using tors_killed G 1)

@[instance_reducible]
def torsMap (n : ℕ) (f : G ⟶ H) : G.tors n ⟶ H.tors n :=
  torsLift (G.torsι n ≫ f) (by simp [← nsmul_comp])

@[reassoc] lemma torsMap_ι (n : ℕ) (f : G ⟶ H) :
    torsMap n f ≫ H.torsι n = G.torsι n ≫ f := rfl

@[simp] lemma torsMap_app (f : G ⟶ H) (x : (G.tors n).pt a) :
    ((torsMap n f).app a x).val = f.app a x.val := rfl

@[simp] lemma torsMap_id (G : GS R) (n : ℕ) : torsMap n (𝟙 G) = 𝟙 _ := rfl

@[reassoc] lemma torsMap_comp (n : ℕ) (f : G ⟶ H) (g : H ⟶ L) :
    torsMap n (f ≫ g) = torsMap n f ≫ torsMap n g := rfl

@[simp] lemma torsMap_add (n : ℕ) (f g : G ⟶ H) :
    torsMap n (f + g) = torsMap n f + torsMap n g := rfl

@[simp] lemma torsMap_zero (G H : GS R) (n : ℕ) :
    torsMap n (0 : G ⟶ H) = 0 := rfl

instance (n : ℕ) (f : G ⟶ H) [Mono f] : Mono (torsMap n f) :=
  have : Mono (torsMap n f ≫ H.torsι n) := by rw [torsMap_ι]; infer_instance
  mono_of_mono _ (H.torsι n)

@[instance_reducible]
def torsFunctor (R : Type) [CommRing R] (n : ℕ) : GS R ⥤ GS R where
  obj G := G.tors n
  map := torsMap n
  map_id G := torsMap_id G n
  map_comp := torsMap_comp n

instance (R : Type) [CommRing R] (n : ℕ) : (torsFunctor R n).Additive where
  map_add := torsMap_add n _ _

instance (n : ℕ) (f : G ⟶ H) [IsIso f] : IsIso (torsMap n f) :=
  inferInstanceAs (IsIso ((torsFunctor R n).map f))

variable {k : ℕ}

@[instance_reducible]
def torsIncl (G : GS R) (h : m ∣ n) : G.tors m ⟶ G.tors n :=
  torsLift (G.torsι m) (by obtain ⟨k,rfl⟩ := h; rw [mul_comm, mul_smul]; simp)

@[simp] lemma torsIncl_app (h : m ∣ n) (x : (G.tors m).pt a) :
    ((G.torsIncl h).app a x).val = x.val := rfl

@[reassoc (attr := simp)] lemma torsIncl_ι (G : GS R) (h : m ∣ n) :
    G.torsIncl h ≫ G.torsι n = G.torsι m := rfl

@[reassoc (attr := simp)] lemma torsIncl_trans (G : GS R) (h : m ∣ n) (h' : n ∣ k) :
    G.torsIncl h ≫ G.torsIncl h' = G.torsIncl (h.trans h') := rfl

instance (G : GS R) (h : m ∣ n) : Mono (G.torsIncl h) :=
  have : Mono (G.torsIncl h ≫ G.torsι n) := by rw [torsIncl_ι]; infer_instance
  mono_of_mono _ (G.torsι n)

@[reassoc] lemma torsIncl_map (h : m ∣ n) (f : G ⟶ H) :
    G.torsIncl h ≫ torsMap n f = torsMap m f ≫ H.torsIncl h := rfl

/-- Restriction of multiplication by `k`. -/
@[instance_reducible]
def torsMul (G : GS R) (k : ℕ) (h : m ∣ n * k) : G.tors m ⟶ G.tors n :=
  torsLift (k • G.torsι m) (by obtain ⟨e,he⟩ := h; rw [← mul_smul, he, mul_comm, mul_smul]; simp)

@[reassoc (attr := simp)] lemma torsMul_ι (G : GS R) (h : m ∣ n * k) :
    G.torsMul k h ≫ G.torsι n = k • G.torsι m := rfl

@[simp] lemma torsMul_app (h : m ∣ n * k) (x : (G.tors m).pt a) :
    ((G.torsMul k h).app a x).val = k • x.val := rfl

@[reassoc] lemma torsMul_map (h : m ∣ n * k) (f : G ⟶ H) :
    G.torsMul k h ≫ torsMap n f = torsMap m f ≫ H.torsMul k h :=
  (cancel_mono (H.torsι n)).mp (by simp [torsMap_ι])

@[reassoc] lemma torsIncl_mul (G : GS R) (h : m ∣ n) (e : n ∣ m * k) :
    G.torsIncl h ≫ G.torsMul k e = k • 𝟙 _ :=
  (cancel_mono (G.torsι m)).mp (by simp)

@[reassoc] lemma torsMul_incl (G : GS R) (e : n ∣ m * k) (h : m ∣ n) :
    G.torsMul k e ≫ G.torsIncl h = k • 𝟙 _ :=
  (cancel_mono (G.torsι n)).mp (by simp)

lemma fpqcExact_tors (e : m = n * k) (h : FpqcEpi (k • 𝟙 G)) :
    FpqcExact (G.torsIncl (show k ∣ m from e ▸ dvd_mul_left k n)) (G.torsMul k (dvd_of_eq e)) := by
  subst m
  refine ⟨(mono_iff_app _).mp inferInstance, ?_, ?_⟩
  · intro S _ a x
    exact ⟨fun h => ⟨⟨x.val,congrArg Subtype.val h⟩,rfl⟩,
      by rintro ⟨y,rfl⟩; exact Subtype.ext y.property⟩
  · intro S _ a x
    obtain ⟨T, _, i, hi, y, hy⟩ := h x.val
    change G.pt _ at y
    have hy : k • y = G.map i (g := i.comp a) rfl x.val := hy
    have e : (n*k) • y = 0 := by rw [mul_smul,hy,← map_nsmul,tors_val_nsmul,map_zero]
    exact ⟨T,_,i,hi,⟨y,e⟩,Subtype.ext hy⟩

lemma FpqcExact.tors {i : G ⟶ H} {q : H ⟶ L} (h : FpqcExact i q)
    (h' : FpqcEpi (n • 𝟙 G)) :
    FpqcExact (torsMap n i) (torsMap n q) := by
  have := h.mono
  refine ⟨(mono_iff_app _).mp inferInstance, ?_, ?_⟩
  · intro S _ a x
    constructor
    · intro e
      obtain ⟨y,hy⟩ := (h.exact a x.val).mp (congrArg Subtype.val e)
      have yn : n • y = 0 :=
        h.injective a (by rw [map_nsmul,hy,map_zero,tors_val_nsmul])
      exact ⟨⟨y,yn⟩,Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext ((h.exact a _).mpr ⟨y.val,rfl⟩)
  · intro S _ a x
    change (L.tors n).pt a at x
    obtain ⟨T, _, b, hb, y, hy⟩ := h.fpqcEpi x.val
    change H.pt (b.comp a) at y
    have hy : q.app _ y = L.map b rfl x.val := hy
    obtain ⟨z,hz⟩ := (h.exact _ (n • y)).mp
      (by rw [map_nsmul,hy,← map_nsmul,tors_val_nsmul,map_zero])
    obtain ⟨U, _, c, hc, t, ht⟩ := h' z
    change G.pt (c.comp (b.comp a)) at t
    have ht : n • t = G.map c rfl z := ht
    let w := H.map c rfl y - i.app _ t
    have wn : n • w = 0 := by
      rw [smul_sub, ← map_nsmul, ← map_nsmul, ht, i.naturality, hz, sub_self]
    have we : q.app _ w = L.map (c.comp b) rfl x.val := by
      rw [map_sub,q.naturality,hy,L.map_map,(h.exact _ _).mpr ⟨t,rfl⟩,sub_zero]
      rfl
    exact ⟨U,_,c.comp b,ff_comp hb hc,⟨w,wn⟩,Subtype.ext we⟩

@[instance_reducible]
def torsKerIso (n : ℕ) (f : G ⟶ H) : (ker f).tors n ≅ ker (torsMap n f) where
  hom := kerLift (torsMap n (kerι f)) (by rw [← torsMap_comp]; simp)
  inv := torsLift
    (kerLift (kerι (torsMap n f) ≫ G.torsι n)
      (by rw [Category.assoc, ← torsMap_ι]; simp))
    ((cancel_mono (kerι f)).mp (by rw [nsmul_comp,kerLift_ι, ← comp_nsmul]; simp))
  hom_inv_id := rfl
  inv_hom_id := rfl

@[reassoc (attr := simp)] lemma torsKerIso_ι (n : ℕ) (f : G ⟶ H) :
    (torsKerIso n f).hom ≫ kerι (torsMap n f) = torsMap n (kerι f) := rfl

@[instance_reducible]
def torsProdIso (G H : GS R) (n : ℕ) :
    (G.prod H).tors n ≅ (G.tors n).prod (H.tors n) where
  hom := prodLift (torsMap n (prodFst G H)) (torsMap n (prodSnd G H))
  inv := torsLift (prodMap (G.torsι n) (H.torsι n)) (hom_ext fun _ x =>
    Prod.ext x.1.property x.2.property)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma torsProdIso_hom_app (x : ((G.prod H).tors n).pt a) :
    (torsProdIso G H n).hom.app a x =
      (⟨x.val.1,(torsMap n (prodFst G H)).app a x |>.property⟩,
       ⟨x.val.2,(torsMap n (prodSnd G H)).app a x |>.property⟩) := rfl

@[simp] lemma torsProdIso_inv_app (x : ((G.tors n).prod (H.tors n)).pt a) :
    ((torsProdIso G H n).inv.app a x).val = (x.1.val,x.2.val) := rfl

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
