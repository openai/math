module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]
variable {P' S' : Type*}
variable [AddCommGroup S'] [PartialOrder S'] [SeamFlip S']
variable [AddCommGroup P'] [PartialOrder P']
variable (fp : P →+o P') (fs : S →+o S')
variable (hf : ∀ x, fs (rev x) = rev (fs x))

namespace SeamTuple

def map (s : SeamTuple I S) (fs : S →+o S') (hf : ∀ x, fs (rev x) = rev (fs x)) :
    SeamTuple I S' where
  atPair i j := fs (s i j)
  diagonal _ := by simp
  symm _ _ := by rw [← hf,s.symm]

variable (s : SeamTuple I S)

@[simp] theorem map_apply (i j) : s.map fs hf i j = fs (s i j) := rfl

def mapHom (fs : S →+o S') (hf : ∀ x, fs (rev x) = rev (fs x)) :
    SeamTuple I S →+o SeamTuple I S' where
  toFun s := s.map fs hf
  monotone' := fun _ _ h _ _ => fs.monotone' (h _ _)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem mapHom_apply (x : SeamTuple I S) : mapHom fs hf x = map x fs hf := rfl

@[simp] theorem mapTw_zero : map (0 : SeamTuple I S) fs hf = 0 :=
  map_zero (mapHom fs hf)

@[simp] theorem mapTw_add (x y : SeamTuple I S) :
    map (x + y) fs hf = map x fs hf + map y fs hf :=
  map_add (mapHom fs hf) x y

@[simp] theorem mapTw_neg (x : SeamTuple I S) :
    map (-x) fs hf = -(map x fs hf) :=
  map_neg (mapHom fs hf) x

@[simp] theorem mapTw_sub (x y : SeamTuple I S) :
    map (x - y) fs hf = map x fs hf - map y fs hf :=
  map_sub (mapHom fs hf) x y

@[simp] theorem mapTw_sum {L : Type*} (s : Finset L) (x : L → SeamTuple I S) :
    map (∑ a ∈ s, x a) fs hf = ∑ a ∈ s, map (x a) fs hf :=
  map_sum (mapHom fs hf) _ _

theorem mapTw_mono :
    Monotone (fun x : SeamTuple I S => map x fs hf) :=
  (mapHom fs hf).monotone'

theorem mapTw_nonneg {x : SeamTuple I S} (h : 0 ≤ x) :
    0 ≤ map x fs hf :=
  map_nonneg (mapHom fs hf) h


@[simp] theorem map_pair (i j : I) (x : S) :
    (pair i j x).map fs hf = pair i j (fs x) := by
  ext
  rw [map_apply,pair_apply,pair_apply]
  split_ifs <;> simp [hf]

@[simp] theorem map_restrict (f : J → I) :
    (s.restrict f).map fs hf = (s.map fs hf).restrict f := rfl

@[simp] theorem map_extend (f : I ↪ J) :
    (s.extend f).map fs hf = (s.map fs hf).extend f := by
  symm
  exact extend_eq _ (by simp) (fun _ hj _ => by simp [hj])

theorem RowFinite.map {s : SeamTuple I S} (h : s.RowFinite) :
    (s.map fs hf).RowFinite :=
  fun i => (h i).subset (by intro j; contrapose; simp; intro h; simp [h])

theorem Null.map [Nulls S] [Nulls S'] {s : SeamTuple I S} (h : s.Null)
    (hn : ∀ ⦃x⦄, x ∈ nulls S → fs x ∈ nulls S') : (s.map fs hf).Null :=
  fun _ _ => hn (h _ _)

end SeamTuple

namespace Twist

def map (D : Twist I P S) (fp : P →+o P') (fs : S →+o S')
    (hf : ∀ x, fs (rev x) = rev (fs x)) : Twist I P' S' :=
  ⟨fun i => fp (D.pole i), D.seam.map fs hf⟩
variable (D E : Twist I P S)

@[simp] theorem pole_map (i) : (D.map fp fs hf).pole i = fp (D.pole i) := rfl

@[simp] theorem seam_map : (D.map fp fs hf).seam = D.seam.map fs hf := rfl

def mapHom (fp : P →+o P') (fs : S →+o S') (hf : ∀ x, fs (rev x) = rev (fs x)) :
    Twist I P S →+o Twist I P' S' where
  toFun D := D.map fp fs hf
  monotone' := fun _ _ h => ⟨fun _ => fp.monotone' (h.1 _),SeamTuple.mapTw_mono fs hf h.2⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] theorem mapHom_apply (x : Twist I P S) : mapHom fp fs hf x = map x fp fs hf := rfl

@[simp] theorem mapTw_zero : map (0 : Twist I P S) fp fs hf = 0 :=
  map_zero (mapHom fp fs hf)

@[simp] theorem mapTw_add (x y : Twist I P S) :
    map (x + y) fp fs hf = map x fp fs hf + map y fp fs hf :=
  map_add (mapHom fp fs hf) x y

@[simp] theorem mapTw_neg (x : Twist I P S) :
    map (-x) fp fs hf = -(map x fp fs hf) :=
  map_neg (mapHom fp fs hf) x

@[simp] theorem mapTw_sub (x y : Twist I P S) :
    map (x - y) fp fs hf = map x fp fs hf - map y fp fs hf :=
  map_sub (mapHom fp fs hf) x y

@[simp] theorem mapTw_sum {L : Type*} (s : Finset L) (x : L → Twist I P S) :
    map (∑ a ∈ s, x a) fp fs hf = ∑ a ∈ s, map (x a) fp fs hf :=
  map_sum (mapHom fp fs hf) _ _

theorem mapTw_mono :
    Monotone (fun x : Twist I P S => map x fp fs hf) :=
  (mapHom fp fs hf).monotone'

theorem mapTw_nonneg {x : Twist I P S} (h : 0 ≤ x) :
    0 ≤ map x fp fs hf :=
  map_nonneg (mapHom fp fs hf) h


@[simp] theorem map_rectangle (p : I → P) :
    (rectangle p).map fp fs hf = rectangle (fp ∘ p) := by ext <;> simp

@[simp] theorem map_base (r : P) :
    (base (I := I) r).map fp fs hf = base (fp r) := by ext <;> simp

@[simp] theorem map_unary (i : I) (p : P) :
    (unary i p).map fp fs hf = unary i (fp p) := by
  ext j
  · by_cases h : j = i <;> simp [h]
  · simp

@[simp] theorem map_pair (i j : I) (x : S) :
    (pair i j x).map fp fs hf = pair i j (fs x) := by
  apply Twist.ext
  · ext; simp
  · simp

theorem support_map : (D.map fp fs hf).support ⊆ D.support := by
  intro i
  contrapose
  simp [notMem_support]
  intros
  simp [*]
theorem live_map (r : P) : (D.map fp fs hf).live (fp r) ⊆ D.live r := by
  unfold live
  rw [← map_base (I := I) fp fs hf r, ← mapTw_sub]
  exact support_map _ _ _ _

@[simp] theorem map_boxplus (r : P) :
    (D.boxplus r E).map fp fs hf =
      (D.map fp fs hf).boxplus (fp r) (E.map fp fs hf) := by simp [boxplus]

@[simp] theorem map_restrict (f : J → I) :
    (D.restrict f).map fp fs hf = (D.map fp fs hf).restrict f := rfl

@[simp] theorem map_extend (f : I ↪ J) :
    (D.extend f).map fp fs hf = (D.map fp fs hf).extend f := by
  apply Twist.ext
  · ext j
    by_cases hj : j ∈ Set.range f
    · rcases hj with ⟨_,rfl⟩; simp
    · simp [hj]
  · simp

@[simp] theorem map_inflate (r : P) (f : I ↪ J) :
    (D.inflate r f).map fp fs hf = (D.map fp fs hf).inflate (fp r) f := by
  simp [inflate]

theorem Null.map [Nulls S] [Nulls S'] {D : Twist I P S} (h : D.Null)
    (hn : ∀ ⦃x⦄, x ∈ nulls S → fs x ∈ nulls S') : (D.map fp fs hf).Null :=
  fun _ _ => hn (h _ _)

end Twist
variable {W W' : Type*} [AddCommGroup W] [PartialOrder W]
variable [AddCommGroup W'] [PartialOrder W']
variable [Mass P W] [Mass S W] [Mass P' W'] [Mass S' W']
variable [Apart S] [Apart S'] [Nulls S] [Nulls S']

variable (P S P' S') in
/-- Change of geometry preserving masses (via a width scale map),
seam flip, the nulls subgroup and seam apartness. This suffices for
wideness; to pull back frames also require `PreservesApart` on poles. -/
@[ext]
structure GeoMap where
  pole : P →+o P'
  seam : S →+o S'
  scale : W →+o W'
  mass_pole (p) : mass (pole p) = scale (mass p)
  mass_seam (s) : mass (seam s) = scale (mass s)
  rev_seam (s) : seam (rev s) = rev (seam s)
  null_seam : ∀ ⦃s⦄, s ∈ nulls S → seam s ∈ nulls S'
  apart_seam : ∀ ⦃s t⦄, apart s t → apart (seam s) (seam t)
variable (φ : GeoMap P S P' S')

namespace GeoMap

attribute [simp] mass_pole mass_seam

def PreservesApart [Apart P] [Apart P'] : Prop :=
  ∀ ⦃p q⦄, apart p q → apart (φ.pole p) (φ.pole q)

abbrev twist (D : Twist I P S) : Twist I P' S' :=
  D.map φ.pole φ.seam φ.rev_seam

@[simp] theorem twist_eq (D : Twist I P S) :
    φ.twist D = D.map φ.pole φ.seam φ.rev_seam := rfl

def twistHom : Twist I P S →+o Twist I P' S' :=
  Twist.mapHom φ.pole φ.seam φ.rev_seam

@[simp] theorem twistHom_apply (D : Twist I P S) :
    φ.twistHom D = D.map φ.pole φ.seam φ.rev_seam := rfl

theorem offset_of_rowFinite {s : SeamTuple I S} (h : s.RowFinite) (i) :
    (s.map φ.seam φ.rev_seam).offset i = φ.scale (s.offset i) := by
  unfold SeamTuple.offset
  rw [map_finsum _ (h.mass_finite i)]
  simp

theorem width_of_rowFinite {D : Twist I P S} (h : D.seam.RowFinite) (i) :
    (φ.twist D).width i = φ.scale (D.width i) := by
  simp [Twist.width,φ.offset_of_rowFinite h]

@[simp] theorem width [Finite I] (D : Twist I P S) (i) :
    (D.map φ.pole φ.seam φ.rev_seam).width i = φ.scale (D.width i) :=
  φ.width_of_rowFinite (SeamTuple.rowFinite_of_finite _) _

end GeoMap
theorem Allowance.map {s : S} {a b : W} (h : Allowance s a b) :
    Allowance (φ.seam s) (φ.scale a) (φ.scale b) := by
  obtain ⟨_,ht,rfl,rfl⟩ := h
  exact ⟨_,ht.map φ.seam φ.null_seam φ.apart_seam,by simp,by simp [← φ.rev_seam]⟩

theorem Separated.map {s t : S} (h : Separated s t) : Separated (φ.seam s) (φ.seam t) := by
  obtain ⟨_,ha,_,hb,hs,ht,h⟩ := h
  exact ⟨_,φ.null_seam ha,_,φ.null_seam hb,
    φ.seam.monotone' hs,φ.seam.monotone' ht,φ.apart_seam h⟩

namespace SeamTuple

variable {s : SeamTuple I S} {U : Set I}

theorem Bill.map {c} (h : s.Bill U c) :
    (s.map φ.seam φ.rev_seam).Bill U (fun i j => φ.scale (c i j)) where
  applies i hi j hj := (h.applies i hi j hj).map φ
  finite i hi := (h.finite i hi).subset (by
    rintro j ⟨hj,hne⟩
    exact ⟨hj,fun e => hne (by simp [e])⟩)

theorem Fits.map {b} (h : s.Fits U b) :
    (s.map φ.seam φ.rev_seam).Fits U (φ.scale ∘ b) := by
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨_,hc.map φ,fun i hi => ?_⟩
  refine (AddMonoidHom.map_finsum_mem' φ.scale.toAddMonoidHom (hc.finite i hi)).ge.trans ?_
  exact φ.scale.monotone' (hb i hi)

end SeamTuple
namespace Twist

variable {D : Twist I P S} {U : Set I} {m : I → W}

theorem BigOn.map_of_rowFinite (h : D.BigOn U m) (hf : D.seam.RowFinite) :
    (φ.twist D).BigOn U (φ.scale ∘ m) := by
  unfold BigOn at *
  rw [show (φ.twist D).width - φ.scale ∘ m = φ.scale ∘ (D.width - m) from
    funext fun i => by
      rw [Pi.sub_apply,φ.width_of_rowFinite hf]; simp]
  exact h.map φ

theorem BigOn.map [Finite I] (h : D.BigOn U m) :
    (φ.twist D).BigOn U (φ.scale ∘ m) :=
  h.map_of_rowFinite φ (SeamTuple.rowFinite_of_finite _)

theorem WideWith.map_of_rowFinite (h : D.WideWith m) (hf : D.seam.RowFinite) :
    (φ.twist D).WideWith (φ.scale ∘ m) :=
  BigOn.map_of_rowFinite φ h hf

theorem WideWith.map [Finite I] (h : D.WideWith m) :
    (φ.twist D).WideWith (φ.scale ∘ m) := BigOn.map φ h

theorem Wide.map_of_rowFinite (h : D.Wide) (hf : D.seam.RowFinite) :
    (φ.twist D).Wide := by
  rw [Wide, ← show φ.scale ∘ (0 : I → W) = 0 from funext fun _ => map_zero _]
  exact WideWith.map_of_rowFinite φ h hf

theorem Wide.map [Finite I] (h : D.Wide) : (φ.twist D).Wide :=
  h.map_of_rowFinite φ (SeamTuple.rowFinite_of_finite _)

end Twist
namespace GeoMap

variable (S) in
def changePole (f : P →+o P') [Mass P' W]
    (h : ∀ p, mass (f p) = mass p) : GeoMap P S P' S where
  pole := f
  seam := OrderAddMonoidHom.id S
  scale := OrderAddMonoidHom.id W
  mass_pole := h
  mass_seam _ := rfl
  rev_seam _ := rfl
  null_seam _ h := h
  apart_seam _ _ h := h

variable (P S) in
def id : GeoMap P S P S := changePole S (OrderAddMonoidHom.id P) (fun _ => rfl)

variable {P'' S'' W'' : Type*}
variable [AddCommGroup S''] [PartialOrder S''] [SeamFlip S''] [Apart S''] [Nulls S'']
variable [AddCommGroup P''] [PartialOrder P'']
variable [AddCommGroup W''] [PartialOrder W''] [Mass P'' W''] [Mass S'' W'']

def trans (φ : GeoMap P S P' S') (ψ : GeoMap P' S' P'' S'') :
    GeoMap P S P'' S'' where
  pole := ψ.pole.comp φ.pole
  seam := ψ.seam.comp φ.seam
  scale := ψ.scale.comp φ.scale
  mass_pole _ := by simp
  mass_seam _ := by simp
  rev_seam _ := by simp [φ.rev_seam,ψ.rev_seam]
  null_seam _ h := ψ.null_seam (φ.null_seam h)
  apart_seam _ _ h := ψ.apart_seam (φ.apart_seam h)

theorem trans_twist (ψ : GeoMap P' S' P'' S'') (D : Twist I P S) :
    (φ.trans ψ).twist D = ψ.twist (φ.twist D) := rfl
end GeoMap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
