module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open Common CategoryTheory

/-- Seats on global node and on Laurent nodes over places w of K. -/
structure Atlas (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) where
  ref : Ref K
  down : Place K → Place ℚ
  glob : Seat (.glob S) (ContinuousMonoidHom.id (GalS K S))
  laur : (w : Place K) → Seat (.laur (down w)) (ref.loc w)
  tags (w : Place K) {F : Finset ℝ} {x : Paint} {g : ℝ → GalAbs K} :
    (laur w).Tags F x g → glob.Tags F x (GalS.proj K S ∘ g)

namespace Atlas
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)

abbrev locChange (w : Place K) : A.glob.Change (A.laur w) where
  le := Node.toLaur ..
  φ := GalS.loc S A.ref w
  ψ := ⟨GalS.proj K S, (GalS.proj K S).continuous⟩
  comm _ _ := map_mul (GalS.proj K S) _ _
  tags := A.tags w

abbrev globDial (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :=
  Dial.via (ContinuousMonoidHom.id (GalS K S)) (ContinuousMonoidHom.id _)

/-- Matched local dial via global quotient. -/
abbrev locDial (w : Place K) := Dial.via (A.ref.loc w) (GalS.proj K S)

variable (N : FRep (GalS K S))

/-- Global station. -/
abbrev M := A.glob.station (globDial K S) N
/-- Local station (matched). -/
abbrev L (w : Place K) := (A.laur w).station (A.locDial w) N

abbrev locRoute (w : Place K) : Route (A.M N) (A.L N w) :=
  ⟨A.locChange w, 𝟙 (N.obj.res (GalS.loc S A.ref w))⟩

lemma locRoute_ab (w : Place K) : (A.locRoute N w).ab = 𝟙 N.ab := rfl
lemma locRoute_matched (w : Place K) : (A.locRoute N w).Matched := by
  intro g; rw [locRoute_ab, Category.id_comp, Category.comp_id]; rfl

end Atlas

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  (n : Node) (ι : H →ₜ* Q) (q : G →ₜ* Q) (h : n.ker ≤ q.ker)
  (e : ∀ d ∈ n.dec, ∃ a, ι a = q d)

/-- Total seat (no sectoring), with tags q of input tuple. -/
abbrev total : Seat n ι where
  K := ⊤
  t := 1
  q := q.comp ⟨(⊤ : Subgroup G).subtype, continuous_subtype_val⟩
  isOpen := isOpen_univ
  ker_le := le_top
  q_ker _ := fun hx => h hx
  hit_stab k hk := e k (by simpa using hk)
  full := true
  full_top _ := rfl

lemma tags_total (F x) : (total n ι q h e).Tags F x (q ∘ x) := by
  refine ⟨1, by simp, fun i _ => ?_⟩
  rw [mul_one]
  exact ⟨trivial,rfl⟩

end Seat

abbrev ratGlob (S : Finset Nat.Primes) :
    Seat (.glob S) (ContinuousMonoidHom.id (GalS ℚ S)) :=
  Seat.total _ _ (GalS.proj ℚ S) (GalRam.proj_ker ℚ S).ge (fun _ _ => ⟨_,rfl⟩)

abbrev ratLaur (v : Place ℚ) : Seat (.laur v) v.loc :=
  Seat.total _ _ (ContinuousMonoidHom.id _) bot_le (fun _ h => h)

lemma ratGlob_tags (S F x) : (ratGlob S).Tags F x (GalS.proj ℚ S ∘ x) :=
  Seat.tags_total ..

lemma ratLaur_tags (v F x) : (ratLaur v).Tags F x x :=
  Seat.tags_total _ _ (ContinuousMonoidHom.id _) ..

/-- Basic rational atlas, global to Laurent. -/
abbrev rational (S : Finset Nat.Primes) : Atlas ℚ S where
  ref := Ref.canon ℚ
  down := fun w => w
  glob := ratGlob S
  laur := ratLaur
  tags w _ _ _ h :=
    Seat.Tags.change₀ h (Node.toLaur S w) (GalS.proj ℚ S)
      le_rfl trivial (fun _ => rfl)

namespace rational

variable {S T : Finset Nat.Primes} (h : S ⊆ T) (N : FRep (GalS ℚ S))

abbrev enlargeChange : (ratGlob S).Change (ratGlob T) where
  le := Node.enlarge h
  φ := GalS.transition ℚ h
  ψ := ⟨_, (GalS.transition ℚ h).continuous⟩
  comm _ _ := map_mul (GalS.transition ℚ h) _ _
  tags k := k.change₀ (Node.enlarge h) (GalS.transition ℚ h) le_rfl trivial (fun _ => rfl)

abbrev enlargeRoute : Route ((rational S).M N)
    ((rational T).M (N.res (GalS.transition ℚ h))) :=
  ⟨enlargeChange h, 𝟙 (N.obj.res (GalS.transition ℚ h))⟩

lemma enlargeRoute_ab : (enlargeRoute h N).ab = 𝟙 N.ab := rfl
lemma enlargeRoute_matched : (enlargeRoute h N).Matched := by
  intro g; rw [enlargeRoute_ab, Category.id_comp, Category.comp_id]; rfl

/-- Enlarging S does not affect local station. -/
lemma enlarge_L (v) :
    (rational T).L (N.res (GalS.transition ℚ h)) v = (rational S).L N v := rfl

lemma enlargeRoute_loc (v) :
    (enlargeRoute h N).trans ((rational T).locRoute (N.res (GalS.transition ℚ h)) v)
      = (rational S).locRoute N v := rfl

end rational

namespace Seat

variable {n : Node} {H Q T : Type} [Group H] [TopologicalSpace H]
    [Group Q] [TopologicalSpace Q] [Group T] [TopologicalSpace T]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] [SecondCountableTopology Q]
    [CompactSpace H]
    {ι : H →ₜ* Q}
    (s : Seat n ι) (r : Dial ι T) (h : Function.Injective ι)
    (M : FRep T)

/-- Change to standard dial. -/
abbrev toStd : Route (s.station r M) (s.station (Dial.std ι h) (M.res r.hom)) :=
  ⟨Seat.Change.refl s, 𝟙 (M.obj.res r.hom)⟩

abbrev ofStd : Route (s.station (Dial.std ι h) (M.res r.hom)) (s.station r M) :=
  ⟨Seat.Change.refl s, 𝟙 (M.obj.res r.hom)⟩

@[simp] lemma toStd_ofStd : (s.toStd r h M).trans (s.ofStd r h M) = .refl _ := rfl
@[simp] lemma ofStd_toStd : (s.ofStd r h M).trans (s.toStd r h M) = .refl _ := rfl

lemma toStd_naturality {M N : FRep T} (f : M ⟶ N) :
    (s.coeff r f).trans (s.toStd r h N)
      = (s.toStd r h M).trans (s.coeff (Dial.std ι h) ((FRep.resFunctor _).map f)) := rfl

end Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
