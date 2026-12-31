module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Apex

/-!
# Fixed-root transfers of Slot Cube calculations

Assuming simultaneous measured kernel is modeled by an incidence
(the socket), the natural restriction steps are just incidence
whenever the socket incidence exists. Consequences for the
ambient-representative calculus.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


open Cello Function

namespace Bridge.Play

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}
variable {A : Affix F B} {M : Coef} {α : Dye M}
variable {b : ℕ → ℝ} {S : Finset VPlace} {h : ℝ}

variable (p : Play A α b S h)
variable {I J : Finset ℕ} {r : ℕ} {d e : ℝ} {w v u : Windows}

open Clutch

structure Socket (hr : r ∈ I) (w v : Windows) (d : ℝ) (x : Post (Paint K)) : Prop where
  short : (fan hr w).Short h
  inc : Inc (F M) x ⟨(fan hr w).cut K, p.pitch (fan hr w) d⟩
  mono : Injective (inc.map.H 1)
  image (a) : a ∈ p.scope.dark hr w v d ↔ p.read (fan hr w) d a ∈ (inc.map.H 1).range

namespace Socket
variable {p} {x y z t : Post (Paint K)}
variable {hr : r ∈ I} {hj : r ∈ J}
variable (xi : p.Socket hr w v d x)

def matchRead (a : ambient p.sys I) (b : (x.slot (F M)).H 1) :=
  xi.inc.map.H 1 b = p.read (fan hr w) d a

variable {xi} {a a' : ambient p.sys I} {b₀ b₁ : (x.slot (F M)).H 1}

lemma sub (g : xi.matchRead a b₀) (h : xi.matchRead a' b₁) :
    xi.matchRead (a-a') (b₀-b₁) := by
  rw [matchRead,map_sub,map_sub,g,h]

lemma van (g : xi.matchRead a b₀) :
    a ∈ p.scope.ky hr w d ↔ b₀ = 0 := by
  rw [p.ky, ← g, map_eq_zero_iff _ xi.mono]

lemma agrees (g : xi.matchRead a b₀) (h : xi.matchRead a' b₁) :
    a-a' ∈ p.scope.ky hr w d ↔ b₀ = b₁ :=
  (van (sub g h)).trans sub_eq_zero

lemma realize [SysAPI] (xi : p.Socket hr w v d x) (b₀) :
    ∃ a ∈ p.scope.dark hr w v d, xi.matchRead a b₀ := by
  obtain ⟨a,g⟩ := p.read_surj xi.short d (xi.inc.map.H 1 b₀)
  exact ⟨a,(xi.image _).mpr ⟨b₀,g.symm⟩,g.symm⟩

lemma find (xi : p.Socket hr w v d x) (ha : a ∈ p.scope.dark hr w v d) :
    ∃ b, xi.matchRead a b := (xi.image _).mp ha

lemma length (xi : p.Socket hr w v d x) :
    E.length (p.scope.ast hr w v d).ob ≤ E.length ((x.slot (F M)).H 1) := by
  let s := p.scope.ast hr w v d
  let L := xi.inc.map.H 1
  let f : s.num →ₗ[E.R] L.range := (p.read (fan hr w) d).restrict (fun _ => (xi.image _).mp)
  let van : ∀ a : s.num, (a:ambient p.sys I) ∈ s.den → f a = 0 :=
    fun _ h => Subtype.ext ((p.ky ..).mp h)
  refine le_trans (E.length_le_of_injective (s.lift f van) (s.inj (fun a ha h => ?_)))
    (E.length_range_of_injective _ xi.mono).le
  rw [s.lift_cls f van ha] at h
  exact (p.ky ..).mpr (congrArg Subtype.val h)

private lemma trans (i : Inc (F M) x y) (j : Inc (F M) y z) (b₀) :
    j.map.H 1 (i.map.H 1 b₀) = (i.trans j).map.H 1 b₀ := by
  obtain ⟨b₀,rfl⟩ := DC.mkH_surjective _ _ b₀
  rw [DC.Hom.H_mkH,DC.Hom.H_mkH,DC.Hom.H_mkH]
  exact congrArg _ (Subtype.ext (Fabric.To.map_trans i j b₀))

lemma goes (g : xi.matchRead a b₀) (yj : p.Socket hj u v e y)
    (l : fan hj u ≤ fan hr w) (le : e ≤ d) (f : Inc (F M) x y) :
    yj.matchRead (rp p.sys l.1 a) (f.map.H 1 b₀) := by
  rw [matchRead,trans f yj.inc, ← p.read_step l rfl le yj.short xi.short, ← g]
  exact (trans (z:=⟨_,_⟩) xi.inc (p.step l rfl le) b₀).symm

variable [SysAPI]

lemma raise (xi : p.Socket hr w v d x) (yi : p.Socket hr u v e y)
    (wu : Thinner I r w u) (le : d ≤ e)
    (f : Inc (F M) y x) (onto : Surjective (f.map.H 1))
    (a) (ha : a ∈ p.scope.dark hr w v d) :
    ∃ c ∈ p.scope.dark hr u v e, c - a ∈ p.scope.ky hr w d := by
  obtain ⟨b,g⟩ := xi.find ha
  obtain ⟨b,rfl⟩ := onto b
  obtain ⟨c,hc,k⟩ := yi.realize b
  have := goes k xi wu.fan_le le f
  rw [rp_self] at this
  exact ⟨c,hc,(agrees this g).mpr rfl⟩

omit [SysAPI] in
private lemma upwards (g : xi.matchRead a b₀) (yj : p.Socket hj w v d y)
    (ij : I ⊆ J) (f : Inc (F M) x y) :
    yj.matchRead (rp p.sys ij a) (f.map.H 1 b₀) :=
  goes g yj (fan_next ij .refl) le_rfl f

lemma critical {I' J' : Finset ℕ} (f : Flag I J I' J' r w v)
    (xi : p.Socket f.rooted w v d x) (yj : p.Socket (f.ij f.rooted) w v d y)
    (zk : p.Socket (f.ik f.rooted) w v d z) (tl : p.Socket (f.il f.rooted) w v d t)
    (patch : Patch (F M) x y z t 1) : f.Square p.scope d := by
  constructor
  · intro a ha j k
    obtain ⟨b,g⟩ := xi.find ha
    exact (van g).mpr (patch.left b ((van (upwards g yj f.ij patch.ab)).mp j)
      ((van (upwards g zk f.ik patch.ac)).mp k))
  · intro a ha b hb e
    obtain ⟨c,g⟩ := yj.find ha
    obtain ⟨v,h⟩ := zk.find hb
    obtain ⟨u,rfl,rfl⟩ := patch.mid c v
      ((agrees (upwards g tl f.jl patch.bd) (upwards h tl f.kl patch.cd)).mp e)
    obtain ⟨w,n,k⟩ := xi.realize u
    exact ⟨w,n,(agrees (upwards k yj f.ij patch.ab) g).mpr rfl,
      (agrees (upwards k zk f.ik patch.ac) h).mpr rfl⟩
  · intro a ha
    obtain ⟨b,g⟩ := tl.find ha
    obtain ⟨c,i,rfl⟩ := patch.right b
    obtain ⟨u,e,h⟩ := yj.realize c
    obtain ⟨v,n,k⟩ := zk.realize i
    exact ⟨u,e,v,n,(agrees (sub (upwards h tl f.jl patch.bd)
      (upwards k tl f.kl patch.cd)) g).mpr rfl⟩

end Socket

lemma socket {hr : r ∈ I} {x : Post (Paint K)}
    (sh : (fan hr w).Short h) (le : Thinner I r v w)
    (g : Inc (F M) x ⟨(fan hr w).cut K,p.pitch (fan hr w) d⟩)
    (mono : Injective (g.map.H 1))
    (im : ∀ z, z ∈ (g.map.H 1).range ↔ ∀ i ∈ I.erase r,
      (p.step ((le.taper_le (i:=i)).fan_le (hr:=hr)) rfl (le_refl d)).map.H 1 z = 0) :
    p.Socket hr w v d x := by
  refine ⟨sh,g,mono,fun a => ?_⟩
  rw [im, Scope.mem_dark]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  have su : (fan hr (taper w v i)).Short h :=
    fun _ hi => Win.Short.of_le (le.taper_le _ hi) (sh _ hi)
  rw [p.ky,p.read_step le.taper_le.fan_le rfl le_rfl su sh,rp_self]

end Bridge.Play

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
