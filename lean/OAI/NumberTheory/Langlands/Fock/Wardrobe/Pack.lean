module

public import OAI.NumberTheory.Langlands.Fock.Wardrobe
public import OAI.NumberTheory.Langlands.Fock.Wallet
import OAI.NumberTheory.Langlands.BiATBasic

/-!
# Packing the rack
-/

public section

namespace OAI.NumberTheory.Langlands.Fock.Wardrobe

open Probe

variable {I Λ : Type} {L : Labels Λ} {C D : Floor → TriCat.{0}}
    {w : Wardrobe Λ (fun s => (C s).ac) (fun s => (D s).ac)}
    {P : Price (C ∅)} {Q : Price (D ∅)}

theorem pack [RackLaw] (g : (w.chassis L).Good)
    (r : Roll P Q Q (w.base L.pair))
    (x : ∀ s, Wallet I P (C s)) (y : ∀ s, Wallet I Q (D s))
    (vx : ∀ s, (x s).Valid) (vy : ∀ s, (y s).Valid)
    (sx : ∃ f, (x ∅).Starts f) (sy : ∃ f, (y ∅).Starts f)
    (δ : ∀ {s t i} (e : Step s i t), ∃ f, (y s).Shows (x t) (w.showAt e) f)
    (μ : ∀ l {s t u} (e : Cut s t u), ∃ f,
      (x s).Mult (x t) (x u) (origin (w.prod l)) (w.prod l e) f)
    (ν : ∀ l {s t u} (e : Cut s t u), ∃ f,
      (x s).Mult (y t) (y u) (w.base l) (w.act l e) f) :
    (lobby w.base L.pair r).Pairable := by
  obtain ⟨F,hF⟩ := sx
  obtain ⟨G,hG⟩ := sy
  choose s d using @δ
  choose m a using μ
  choose n b using ν
  let v : Wardrobe Λ (fun i => (x i).cat) (fun i => (y i).cat) := ⟨s,m,n⟩
  have c : (v.chassis L).Good :=
    g.desc (fun u => (vx (Lane.slots u)).law) (fun u j => (vy (Lane.others u j)).law)
      (fun p => (a (L.tag p) p.pass).tag.some)
      (fun p => fun h => (b (L.tag p) (p.active h)).tag.some)
      (fun h => (d (Lane.step h)).tag.some)
  obtain ⟨tr,t⟩ := c
  have iso : BiAI ((v.base L.pair).pre F G) (r.atCenter.post G) :=
    (Wallet.triangle (vy ∅) hF hG r (b L.pair (.lunit ∅))).some
  let R := { Chassis.trunk tr with
    rp := fun u => (x (Lane.slots u)).length
    rm := fun u j => (y (Lane.others u j)).length
    belt := fun u j => (y (Lane.others u j)).belt
    read := fun u j => (y (Lane.others u j)).read
    left := fun _ => F
    right := fun _ => G
    pair := fun _ _ => G
    iso := fun i j =>
      ((BiAI.ofEq (v.chassis_pair L i j)).pre F G).trans iso
    : Rack _ _ (lobby w.base L.pair r) }
  apply RackLaw.pairable (R:=R)
  exact {
    toValid := t
    nonneg := fun h => h.1.nonneg
    linP := fun u => (vx (Lane.slots u)).linear
    linM := fun u j => (vy (Lane.others u j)).linear
    belt_ok := fun u j => (vy (Lane.others u j)).belt_ok
    tame := fun u j => (vy (Lane.others u j)).tame
    exact_prod := fun p => (a (L.tag p) p.pass).exact
    exact_act := fun p => fun h => (b (L.tag p) (p.active h)).exact
    exact_see := fun h => (d (Lane.step h)).exact
    rp_prod := fun p => (a (L.tag p) p.pass).value
    rp_see := fun h => (d (Lane.step h)).value
    scales := fun p => fun h => (b (L.tag p) (p.active h)).scales
    left_exact := fun _ => hF.exact
    right_exact := fun _ => hG.exact
    pair_exact := fun _ _ => hG.exact
    left_rank := fun _ => hF.value
    right_rank := fun _ => hG.value
    pair_rank := fun _ _ => hG.value
    right_scales := fun _ => hG.scales
    pair_scales := fun _ _ => hG.scales
    read_right := fun _ => fun h => hG.score h.1
    read_pair := fun _ _ => fun h => hG.score h.1
    read_adds := fun u j => fun h => (vy (Lane.others u j)).adds h.1
    read_bound := fun u j => fun h => (vy (Lane.others u j)).bound h.1
    read_act := fun p => fun i => fun h =>
      (b (L.tag p) (p.active i)).score h.1 (h.2 (L.tag p))
  }

end OAI.NumberTheory.Langlands.Fock.Wardrobe
